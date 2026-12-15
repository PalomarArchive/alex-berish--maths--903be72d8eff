module

public import Brocard.FiberLocal
public import OAI.NumberTheory.Beal.Cyclic.Shape

@[expose] public section

/-! The rational one-point specialization of openai/math's cyclic Global
inequality. Unlike Cyclic/FiberGlobal.lean, the choice of test slope and
whether to use an active flag depends on the prime. -/

set_option autoImplicit false
namespace Brocard.FiberCalc
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber Real Finset
noncomputable section

private lemma sum_award {n U V : ℕ} (du : U ∣ n.factorial) (dv : V ∣ n.factorial) :
    HasPrimeSum (fun p => award (U.factorization p.val) (V.factorization p.val))
      (total n U V) := by
  have vanish (p : ℕ) (hp : p.Prime) (hn : ¬ p ≤ n) :
      award (U.factorization p) (V.factorization p) = 0 := by
    have hu : ¬p ∣ U := fun h => hn (prime_le_of_dvd hp (h.trans du))
    have hv : ¬p ∣ V := fun h => hn (prime_le_of_dvd hp (h.trans dv))
    simp [award, Nat.factorization_eq_zero_of_not_dvd hu, Nat.factorization_eq_zero_of_not_dvd hv]
  constructor
  · have fin : {p : Nat.Primes | p.val ≤ n}.Finite :=
      (Set.finite_Iic n).preimage Subtype.val_injective.injOn
    apply fin.subset
    intro p hp
    by_contra bad
    exact hp (vanish p.val p.property bad)
  · let f := fun p : ℕ => award (U.factorization p) (V.factorization p) * log p
    refine (finsum_subtype_eq_finsum_cond (f := f) Nat.Prime).trans
      (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p ne
    rw [mem_filter, mem_range]
    refine ⟨fun hp => ⟨Nat.lt_succ_of_le ?_, hp⟩, And.right⟩
    by_contra bad
    exact ne (by simp only [f, vanish p hp bad, zero_mul])

private lemma sum_loss :
    HasPrimeSum (fun p => six.loss p.val) six.totalLoss := by
  simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
    (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

private lemma orbit {z : Qbar} {X : ℤ} (hx : 1 < X.natAbs)
    (hz : z^2 = (X : Qbar)) (w : Qbar) :
    ∃ R : Finset Qbar, z ∈ R ∧ -z ∈ R ∧ R.card ≤ 4 ∧
      inverseStable w R ∧ (∀ a ∈ R, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1) := by
  classical
  let R : Finset Qbar := {z, -z, z⁻¹, -z⁻¹}
  have mem (a : Qbar) : a ∈ R ↔ a^2 = (X : Qbar) ∨ (a⁻¹)^2 = (X : Qbar) := by
    simp only [R, mem_insert, mem_singleton, ← hz, sq_eq_sq_iff_eq_or_eq_neg,
      inv_eq_iff_eq_inv, inv_neg, or_assoc]
  have h0 : (X : Qbar) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have h1 : (X : Qbar) ≠ 1 := by exact_mod_cast show X ≠ 1 from by omega
  refine ⟨R, by simp [R], by simp [R], ?_, ?_, ?_⟩
  · have c := card_insert_le z ({-z, z⁻¹, -z⁻¹} : Finset Qbar)
    have d := card_insert_le (-z) ({z⁻¹, -z⁻¹} : Finset Qbar)
    have e := card_insert_le (z⁻¹) ({-z⁻¹} : Finset Qbar)
    rw [card_singleton] at e
    unfold R
    omega
  · intro a ha σ
    have sq (b : Qbar) (hb : b^2 = (X : Qbar)) : (σ b)^2 = (X : Qbar) := by
      rw [← map_pow, hb, map_intCast]
    have hσ : σ a ∈ R := by
      rw [mem, ← map_inv₀]
      exact (mem a).mp ha |>.imp (sq a) (sq a⁻¹)
    refine ⟨fun _ => hσ, fun _ => ?_⟩
    rw [mem, inv_inv, or_comm]
    exact (mem _).mp hσ
  · intro a ha
    rw [mem] at ha
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [Ne.symm h0, Ne.symm h1] at ha

private lemma at_infinity {X : ℤ} {U : ℕ} (hu : 1 < U) (ex : X.natAbs = U)
    {z : ℂ} (hz : z^2 = (X : ℂ)) :
    log (‖z‖ ^ ((2:ℝ)/3) + 1) ≤ 1/3 * log U + 1 := by
  have hU : 1 ≤ (U:ℝ) := by exact_mod_cast hu.le
  have h2 : ‖z‖ ^ 2 = (U:ℝ) := by
    rw [← norm_pow, hz, ← ex]
    simp
  have hr : ‖z‖ ^ ((2:ℝ)/3) = (U:ℝ) ^ ((1:ℝ)/3) := by
    rw [← h2, ← rpow_natCast_mul (norm_nonneg _)]
    norm_num
  rw [hr]
  have ge := one_le_rpow hU (by norm_num : (0:ℝ) ≤ 1/3)
  have pos : 0 < (U:ℝ) := by linarith
  refine (log_le_log (by positivity)
    (show (U:ℝ)^((1:ℝ)/3) + 1 ≤ 2 * (U:ℝ)^((1:ℝ)/3) by linarith)).trans ?_
  rw [log_mul (by norm_num) (by positivity), log_rpow pos]
  linarith only [log_two_lt_d9]

private lemma min_zero (p : Nat.Primes) {X : ℤ} (hx : X ≠ 0)
    {r : PadicAlgCl p.val} (hr : r^2 = (X : PadicAlgCl p.val)) :
    six.s.padMin r 1 = 0 := by
  have he := (JExact.intCast (p := p.val) hx).val
  rw [← hr] at he
  have hv := he.of_pow (by decide : 2 ≠ (0:ℕ))
  rw [Shape.padMin, hv.padVal, VExact.one.padVal,
    min_eq_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), mul_zero]

private lemma count_cost (k : ℕ) (lo : 0 < k) (hi : k ≤ 4) :
    six.s.delta + max 0 (log ((six.s.n:ℝ) * k / 2) + budget six.q)
      + six.totalLoss ≤ 3.002 := by
  refine le_trans ?_ expense_six
  rw [expense, d_six]
  refine add_le_add (add_le_add le_rfl (max_le_max le_rfl
    (add_le_add (log_le_log ?_ ?_) le_rfl))) le_rfl
  · have pos := six.s.n_pos
    positivity
  · have h : (k:ℝ) ≤ 4 := by exact_mod_cast hi
    rw [show six.s.n = 3 from by decide]
    norm_num
    linarith

/-- Exact signed-point consequence of the upstream global comparison. -/
theorem signed_of_global (global : Global Shape.Local) : SignedBound := by
  intro n U V X ex et hu hv du dv big
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (X : Qbar) (show 0 < 2 by decide)
  obtain ⟨w,hw⟩ := six.s.exists_root Qbar
  obtain ⟨R,rp,rm,hi,stable,avoid⟩ := orbit (ex.symm ▸ hu) hz w
  have lo := Finset.card_pos.mpr (show R.Nonempty from ⟨z,rp⟩)
  let a : Bool → Qbar := fun i => bif i then z else -z
  have a_sq (i : Bool) : a i ^ 2 = (X : Qbar) := by cases i <;> simp [a, hz]
  have a_in (i : Bool) : a i / 1 ∈ R := by
    cases i <;> simp [a, rp, rm]
  have net := (sum_award du dv).sub sum_loss
  let A : ℝ := 1/3 * log U + 1
  have cap : 9 + primeSum (fun _ => 0) ≤ A := by
    rw [HasPrimeSum.zero.eq]
    unfold A
    linarith
  have top (i : Bool) (σ : Qbar →+* ℂ) :
      log (‖σ (a i)‖ ^ ((2:ℝ)/six.s.n) + ‖σ (1:Qbar)‖ ^ ((2:ℝ)/six.s.n)) ≤ A := by
    have eq : σ (a i) ^ 2 = (X : ℂ) := by rw [← map_pow, a_sq, map_intCast]
    simpa [s, Shape.n, A] using at_infinity hu ex eq
  have cost := count_cost _ lo hi
  suffices total n U V - six.totalLoss ≤
      A + six.s.delta + max 0 (log ((six.s.n : ℝ) * R.card / 2) + budget six.q) by
    unfold A at this
    linarith only [this, cost]
  rw [← net.eq]
  refine global six.s w R a (fun _ => 1) six.q A _ _ hw stable avoid a_in
    six.one_lt_q net.fin HasPrimeSum.zero.fin top ?_ cap
  intro p σ
  have eq : σ z ^ 2 = (X : PadicAlgCl p.val) := by rw [← map_pow, hz, map_intCast]
  have ne : X ≠ 0 := by omega
  obtain ⟨u,v,pu,pv,b⟩ := local_award (p := p) (by omega : 0 < U) hv ex et eq
  refine ⟨fun i => bif i then u else v, ?_, ?_⟩
  · intro i
    rw [map_one, div_one]
    refine ⟨?_, le_of_eq (min_zero p (r := σ (a i)) ne
      (by rw [← map_pow, a_sq, map_intCast]))⟩
    cases i
    · simpa [a] using pv
    · simpa [a] using pu
  · have mn (i : Bool) : six.s.padMin (σ (a i)) (σ (1:Qbar)) = 0 := by
      rw [map_one]
      exact min_zero p ne (by rw [← map_pow, a_sq, map_intCast])
    simp only [mn, add_zero, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
    exact b

end
end Brocard.FiberCalc
