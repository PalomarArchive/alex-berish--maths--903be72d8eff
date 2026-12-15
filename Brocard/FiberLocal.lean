module

public import Brocard.Sharp
public import OAI.NumberTheory.Beal.Cyclic.FiberNumbers

@[expose] public section

/-! Variant of the local calculation in openai/math,
lean/OAI/NumberTheory/Beal/Cyclic/{FiberLocal,Rational}.lean (Apache-2.0).
Crucial change: choose a different admissible slope at each prime,
and use a passive square-root certificate at small nonzero valuations. -/

set_option autoImplicit false
namespace Brocard.FiberCalc
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section

private lemma upgraded :
    2 * 0.44 ≤ six.unitGain 5 true + six.unitGain 5 six.same ∧
    2 * 0.46 ≤ six.unitGain 12 true + six.unitGain 12 six.same := by
  let c (b : Bool) := Real.exp (-six.s.weightLog b / 2) * Real.sqrt six.q
  have hc (b : Bool) : 0 ≤ c b :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  exact rates (hc true) (hc six.same) valid_six.tame

private lemma valid5 : six.Valid 5 0.44 := by
  refine ⟨?_, ?_, upgraded.1⟩ <;> norm_num [minM, cap, show six ≠ four by decide]

private lemma valid12 : six.Valid 12 0.46 := by
  refine ⟨?_, ?_, upgraded.2⟩ <;> norm_num [minM, cap, show six ≠ four by decide]

private lemma slope (t : ℕ) (h : 3 ≤ t) :
    ∃ M j : ℝ, six.Valid M j ∧ M ≤ t ∧ award 0 t ≤ j * t := by
  by_cases h12 : 12 ≤ t
  · exact ⟨12, 0.46, valid12, by exact_mod_cast h12, by simp [award, h12]⟩
  by_cases h5 : 5 ≤ t
  · exact ⟨5, 0.44, valid5, by exact_mod_cast h5, by simp [award, h12, h5]⟩
  refine ⟨3, 0.40026, valid_six, by exact_mod_cast h, ?_⟩
  simp only [award, ite_eq_right h12, ite_eq_right h5, ite_eq_left h]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

private lemma price (x t : ℕ) (h : t < 3) :
    award x t ≤ 0 ∧ (x = 0 ∨ award x t ≤ (x : ℝ)/6 - 1) := by
  by_cases z : x = 0
  · exact ⟨by simp [award, z, show ¬12 ≤ t by omega, show ¬5 ≤ t by omega, not_le.mpr h],
      .inl z⟩
  simp only [award, ite_eq_right z]
  exact ⟨min_le_left _ _, Or.inr (min_le_right _ _)⟩

variable {p : Nat.Primes} {r : PadicAlgCl p.val}

private lemma passive {x D g : ℝ} (hx : 0 ≤ x)
    (he : JExact (r ^ 2) x (x-D)) (hD : 0 ≤ D) (hg : g ≤ 0)
    (hr : g ≤ x/6-D) : six.s.Local p six.q r (g - six.loss p.val) := by
  have h2 : VExact p.val ((2 : ℕ) : PadicAlgCl p.val)
      (if p.val = 2 then 1 else 0) := by rw [Nat.cast_ofNat]; exact .two
  have jet := he.of_pow h2
  rw [sub_sub] at jet
  refine .inactive jet ?_ (le_min ?_ ?_)
  · split_ifs <;> linarith
  · simp [loss, s, Shape.vd, Shape.wild, Shape.n]
    split_ifs <;> linarith
  · rw [abs_of_nonneg (div_nonneg hx (Nat.cast_nonneg _))]
    simp [loss, s, Shape.vd, Shape.wild, Shape.n]
    split_ifs <;> linarith

private lemma integer_jet (X : ℤ) {U : ℕ} (hu : 0 < U) (ex : X.natAbs = U) :
    JExact (X : PadicAlgCl p.val) (U.factorization p.val)
      ((U.factorization p.val : ℝ) - 1) := by
  have ne : X ≠ 0 := by omega
  rw [Nat.factorization_def U p.property, ← ex]
  exact .intCast ne

private lemma inactive_pair {X : ℤ} {x t : ℕ}
    (hx : JExact (X : PadicAlgCl p.val) x ((x : ℝ)-1))
    (hr : r^2 = (X : PadicAlgCl p.val)) (ht : t < 3) :
    six.s.Local p six.q r (award x t - six.loss p.val) := by
  obtain ⟨gn,ge⟩ := price x t ht
  rcases ge with z | ge
  · subst x
    rw [Nat.cast_zero] at hx
    have hu : JExact (r^2) 0 (0-0) := by
      rw [hr, sub_zero]
      exact (JBound.intCast X).exact hx.val
    exact passive le_rfl hu le_rfl gn (by simpa using gn)
  · rw [← hr] at hx
    exact passive (Nat.cast_nonneg _) hx (by norm_num) gn ge

lemma local_award {X : ℤ} {U V : ℕ} (hu : 0 < U) (hv : 0 < V)
    (ex : X.natAbs = U) (et : (X-1).natAbs = V)
    (hr : r^2 = (X : PadicAlgCl p.val)) :
    ∃ a b, six.s.Local p six.q r a ∧ six.s.Local p six.q (-r) b ∧
      2 * (award (U.factorization p.val) (V.factorization p.val) - six.loss p.val)
      ≤ a + b := by
  have hx := integer_jet (p := p) X hu ex
  by_cases ht : V.factorization p.val < 3
  · exact ⟨_, _, inactive_pair hx hr ht, inactive_pair hx (by rwa [neg_sq]) ht,
      (two_mul _).le⟩
  have he := integer_jet (p := p) (X-1) hv et
  rw [Int.cast_sub, Int.cast_one] at he
  have z : U.factorization p.val = 0 := by
    by_contra ne
    have pos : (0:ℝ) < U.factorization p.val :=
      by exact_mod_cast Nat.pos_of_ne_zero ne
    have e := hx.val.sub_of_ne VExact.one pos.ne'
    rw [min_eq_right pos.le] at e
    have h0 := he.val.unique e
    exact ht (by have : V.factorization p.val = 0 := by exact_mod_cast h0
                 omega)
  rw [z, Nat.cast_zero] at hx
  rw [z]
  obtain ⟨M,j,valid,lo,net⟩ := slope _ (le_of_not_gt ht)
  have inp : six.Input M j (X : PadicAlgCl p.val) 1
      (award 0 (V.factorization p.val)) := by
    refine .mk (tax := 0) ⟨le_rfl, hx, ?_⟩
      ⟨le_rfl, JExact.one.mono (by norm_num), ?_⟩
      (min_self _) he (.inr lo) le_rfl (by simpa using net)
    · simpa using (JBound.intCast X).exact hx.val
    · simpa using (JExact.one (p := p.val))
  exact inp.gain valid (r := r) (by simpa [k] using hr)

end
end Brocard.FiberCalc
