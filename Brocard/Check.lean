module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
A finite factorial sieve with one modular witness per exclusion.
The checker accepts arbitrary natural inputs. It never assumes that a
modulus is prime, that a witness generator is correct, or that a
purported restart residue was calculated correctly.
-/
namespace Brocard.Cert

/-- An elementary infinite descent, even for a composite modulus. -/
theorem no_minus_one (d : ℕ) (hd : d % 4 = 3) (x : ℕ) :
    ¬ d ∣ x * x + 1 := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    intro h
    have hd0 : 0 < d := by omega
    let r := x % d
    have hr : r < d := Nat.mod_lt x hd0
    have hm : (r * r + 1) % d = 0 := by
      rw [Nat.add_mod, show r * r % d = x * x % d from (Nat.mul_mod x x d).symm,
        ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd h
    have he : ∃ y < d, y % 2 = 0 ∧ (y * y + 1) % d = 0 := by
      by_cases ev : r % 2 = 0
      · exact ⟨r, hr, ev, hm⟩
      let y := d - r
      have hy : y + r = d := by omega
      refine ⟨y, by omega, by omega, ?_⟩
      have eq : y * y + 1 + d * r = r * r + 1 + d * y := by rw [← hy]; ring
      calc
        (y * y + 1) % d = (y * y + 1 + d * r) % d := by simp
        _ = (r * r + 1 + d * y) % d := by rw [eq]
        _ = 0 := by simpa using hm
    obtain ⟨y, hy, even, div⟩ := he
    obtain ⟨e, eq⟩ := Nat.dvd_of_mod_eq_zero div
    have hey : y * y % 4 = 0 := by
      obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero even
      exact Nat.mod_eq_zero_of_dvd ⟨b*b, by ring⟩
    have he4 : e % 4 = 3 := by
      have H := congrArg (fun v => v % 4) eq
      change (y * y + 1) % 4 = (d * e) % 4 at H
      rw [Nat.add_mod, hey, Nat.mul_mod d e, hd] at H
      omega
    have hlt : e < d := by
      by_contra! bad
      have h1 := Nat.mul_le_mul_left d bad
      have h2 := Nat.mul_le_mul hy hy
      have h3 : 0 < e := by omega
      have h4 := Nat.mul_le_mul_left d h3
      by_cases zy : y = 0
      · simp [zy] at eq
        rw [Nat.mul_one] at h4
        omega
      have yy : 1 ≤ y := by omega
      rw [Nat.succ_eq_add_one] at h2
      nlinarith only [h1, h2, yy, eq]
    exact ih e hlt he4 y ⟨d, eq.trans (Nat.mul_comm _ _)⟩


/-- The word encodes a modulus 3 mod 4 and a multiplier. -/
def ok (T B R L f w : ℕ) : Bool :=
  let p := 4 * (B + (w % R) / L) + 3
  let t := w % L
  (T % p == 0) && (((f+1)*t*t+1) % p == 0)

/-- A success returns one more than the final residue. Zero signals failure. -/
def sweep (T B R L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, f, _ => f+1
  | k+1, i, f, w =>
    if ok T B R L f w || i == 4 || i == 5 || i == 7 then
      sweep T B R L k (i+1) ((i+1)*f%T) (w/R)
    else 0

theorem exclusion {T B R L f w i m : ℕ} (hf : i.factorial % T = f)
    (ho : ok T B R L f w = true) (he : i.factorial + 1 = m^2) : False := by
  let p := 4 * (B + (w % R) / L) + 3
  let t := w % L
  have hd : 3 = p % 4 := by unfold p; omega
  have test : T % p = 0 ∧ ((f+1)*t*t+1) % p = 0 := by
    simpa only [ok, p, t, Bool.and_eq_true, beq_iff_eq] using ho
  have hh : f % p = i.factorial % p := by
    rw [← hf, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero test.1)]
  have h1 : (m*t)*(m*t) + 1 = (i.factorial + 1)*t*t + 1 := by rw [he]; ring
  apply no_minus_one p hd.symm (m*t)
  apply Nat.dvd_of_mod_eq_zero
  rw [h1]
  calc
    _ = ((f+1)*t*t+1) % p := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod (i.factorial+1), Nat.add_mod i.factorial,
          ← hh, ← Nat.add_mod f 1 p, ← Nat.mul_mod (f+1) t p,
          ← Nat.mul_mod ((f+1)*t) t p, ← Nat.add_mod ((f+1)*t*t) 1 p]
    _ = 0 := test.2

def Window (T i j f g : ℕ) : Prop :=
  i.factorial % T = f →
  j.factorial % T = g ∧
    ∀ n m : ℕ, i ≤ n → n < j → n.factorial + 1 = m^2 → n = 4 ∨ n = 5 ∨ n = 7

lemma join {T i j k f g h : ℕ} (l : Window T i j f g) (r : Window T j k g h) :
    Window T i k f h := by
  intro hf
  obtain ⟨hg, hl⟩ := l hf
  obtain ⟨hh, hr⟩ := r hg
  refine ⟨hh, ?_⟩
  intro n m hi hk he
  rcases lt_or_ge n j with hj | hj
  · exact hl n m hi hj he
  · exact hr n m hj hk he


lemma window_of_sweep (T B R L k i f w g : ℕ)
    (hc : sweep T B R L k i f w = g+1) :
    Window T i (i+k) f g := by
  induction k generalizing i f w with
  | zero =>
    rw [sweep] at hc
    simp only [Nat.add_zero]
    intro hf
    exact ⟨hf.trans (Nat.succ.inj hc), fun _ _ h₁ h₂ => False.elim (by omega)⟩
  | succ k ih =>
    rw [sweep] at hc
    split at hc
    next test =>
      intro hf
      have hnext : (i+1).factorial % T = (i+1)*f % T := by
        rw [Nat.factorial_succ, ← hf, Nat.mul_mod_mod]
      obtain ⟨hfin, rest⟩ := ih _ _ _ hc hnext
      rw [show i + (k+1) = i+1+k by omega]
      refine ⟨hfin, ?_⟩
      intro n m hi hn he
      by_cases ei : n = i
      · subst n
        simp only [Bool.or_eq_true, beq_iff_eq] at test
        rcases test with ((a | a) | a) | a
        · exact (exclusion hf a he).elim
        all_goals omega
      · exact rest n m (by omega) hn he
    next => omega

end Brocard.Cert
