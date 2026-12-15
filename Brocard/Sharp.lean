module

public import Brocard.Weight
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Prime-by-prime accounting for the two signed rational points. -/

namespace Brocard.FiberCalc

open Finset Real Brocard.Kernel
noncomputable section

/-- The six-sheet unit-gain formula after collecting the M-independent
exponential and square-root factors into a. -/
def score₀ (M a : ℝ) : ℝ :=
  2 * (a * √(((M-1)/M) * (2*1 - (M-1)/M)) - 1) / (31/8 - 1)

theorem rates {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h3 : 2 * 0.40026 ≤ score₀ 3 a + score₀ 3 b) :
    2 * 0.44 ≤ score₀ 5 a + score₀ 5 b ∧
    2 * 0.46 ≤ score₀ 12 a + score₀ 12 b := by
  have u : √((8:ℝ)/9) ≤ 0.94281 := sqrt_le_iff.mpr (by norm_num)
  have v : 0.97979 ≤ √((24:ℝ)/25) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have w : 0.995 ≤ √((143:ℝ)/144) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have ab := add_nonneg ha hb
  norm_num [score₀] at h3 u v w ⊢
  have lo : 3.3418 ≤ a + b := by
    linarith only [h3, mul_le_mul_of_nonneg_left u ab]
  constructor
  · linarith only [lo, mul_le_mul_of_nonneg_left v ab]
  · linarith only [lo, mul_le_mul_of_nonneg_left w ab]

/-- Reward for a signed integer whose value and shift have orders x and t. -/
def award (x t : ℕ) : ℝ :=
  if x = 0 then
    if 12 ≤ t then 0.46 * t else
    if 5 ≤ t then 0.44 * t else
    if 3 ≤ t then 0.4 * t else 0
  else min 0 ((x:ℝ)/6 - 1)

lemma paired_large (k : ℕ) (hk : 12 ≤ k) :
    0.46 * k ≤ award 0 k + award k 0 := by
  have h : (12:ℝ) ≤ k := by exact_mod_cast hk
  have e : (0:ℝ) ≤ (k:ℝ)/6 - 1 := by linarith only [h]
  simp [award, hk, show k ≠ 0 by omega, min_eq_left e]

lemma paired_small (k : ℕ) (hk : k < 12) :
    0.46 * k ≤ award 0 k + award k 0 + W k := by
  interval_cases k <;> norm_num [award, W, min_def]

def total (n U V : ℕ) : ℝ :=
  ∑ p ∈ (range (n + 1)).filter Nat.Prime,
    award (U.factorization p) (V.factorization p) * log p

lemma prime_le_of_dvd {n p : ℕ} (hp : p.Prime) (h : p ∣ n.factorial) : p ≤ n := by
  induction n with
  | zero => exact False.elim (hp.not_dvd_one (by simpa using h))
  | succ n ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact Nat.le_of_dvd (by omega) h
    · exact (ih h).trans (Nat.le_succ _)

private lemma log_on_range {n U : ℕ} (h : U ∣ n.factorial) :
    log U = ∑ p ∈ (range (n + 1)).filter Nat.Prime,
      (U.factorization p : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum]
  apply sum_subset
  · intro p hp
    have ne := Finsupp.mem_support_iff.mp hp
    have prime : p.Prime := by
      by_contra bad
      exact ne (Nat.factorization_eq_zero_of_not_prime _ bad)
    have dvd : p ∣ U := by
      by_contra bad
      exact ne (Nat.factorization_eq_zero_of_not_dvd bad)
    exact mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (prime_le_of_dvd prime (dvd.trans h))), prime⟩
  · intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]

lemma atom_or {U V : ℕ} (h : U = V + 1) (p : ℕ) (hp : p.Prime) :
    U.factorization p = 0 ∨ V.factorization p = 0 := by
  by_cases hd : p ∣ U
  · right
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hv
    rw [h] at hd
    exact hp.not_dvd_one ((Nat.dvd_add_right hv).mp hd)
  · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)


/-- On a factorial the first Legendre quotient is exact at small multiplicity.
For the complementary primes it already guarantees the zero-loss range.
We account for removing the factor 4 even at p = 2. -/
lemma first_quotient {U V n p : ℕ} (hn : 49152 ≤ n) (hp : p.Prime)
    (hu : 0 < U) (hv : 0 < V) (he : 4 * (U*V) = n.factorial) :
    12 ≤ U.factorization p + V.factorization p ∨
    U.factorization p + V.factorization p = n/p := by
  have hx : n.factorial.factorization p =
      Nat.factorization 4 p + (U.factorization p + V.factorization p) := by
    rw [← he, Nat.factorization_mul (by decide) (Nat.mul_pos hu hv).ne',
      Nat.factorization_mul hu.ne' hv.ne']
    rfl
  by_cases h : 14 ≤ n / p
  · left
    have hp2 := hp.two_le
    have lo : (p*(n/p)).factorial.factorization p ≤ n.factorial.factorization p :=
      (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p
    rw [Nat.factorization_factorial_mul hp] at lo
    have ub : Nat.factorization 4 p ≤ 2 :=
      Nat.factorization_le_of_le_pow (by nlinarith [hp2])
    omega
  · right
    have h' : n < 14 * p := (Nat.div_lt_iff_lt_mul hp.pos).mp (by omega)
    have p14 : 14 ≤ p := by omega
    have h2 : n < p^2 := by nlinarith only [h', Nat.mul_le_mul_right p p14]
    have hd : ¬p ∣ 4 := fun bad => by have := Nat.le_of_dvd (by decide : 0 < 4) bad; omega
    have hl : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) h2
    rw [Nat.factorization_factorial hp hl, Nat.factorization_eq_zero_of_not_dvd hd] at hx
    have single : Ico 1 2 = ({1}:Finset ℕ) := by decide
    simpa [single] using hx.symm

lemma pointwise {x t d : ℕ} (sep : x = 0 ∨ t = 0)
    (cut : 12 ≤ x+t ∨ x+t = d) :
    0.46 * ((x:ℝ) + t) ≤ award x t + award t x + W d := by
  have a : 0.46 * (↑(x+t) : ℝ) ≤ award 0 (x+t) + award (x+t) 0 + W d := by
    rcases lt_or_ge (x+t) 12 with lt | ge
    · rw [← (cut.resolve_left (by omega))]
      exact paired_small _ lt
    · exact le_trans (paired_large _ ge) (le_add_of_nonneg_right (W_nonneg d))
  rcases sep with rfl | rfl
  · simpa only [Nat.zero_add,Nat.cast_zero,zero_add] using a
  · simpa only [Nat.add_zero,Nat.cast_zero,add_zero,add_comm (award x 0)] using a

lemma prime_le_cost (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, W (n/p) * log p ≤ cost n := by
  refine le_trans (b := ∑ p ∈ (range (n+1)).filter Nat.Prime,
    W (n/p) * ArithmeticFunction.vonMangoldt p) ?_ ?_
  · refine le_of_eq (sum_congr rfl fun p h => ?_)
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp h).2]
  unfold cost
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hr, prime⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨prime.pos, Nat.le_of_lt_succ (mem_range.mp hr)⟩
  · exact fun _ _ _ => mul_nonneg (W_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

lemma paired {U V n : ℕ} (hn : 49152 ≤ n) (he : 4 * (U * V) = n.factorial)
    (hv : 0 < V) (h : U = V + 1)
    (hu : U ∣ n.factorial) (hw : V ∣ n.factorial) :
    0.46 * log ((U : ℝ) * V) ≤ total n U V + total n V U +
      cost n := by
  have up : 0 < U := by omega
  rw [log_mul (by positivity) (by positivity), log_on_range hu, log_on_range hw]
  refine le_trans ?_ (add_le_add le_rfl (prime_le_cost n))
  simp only [total, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have pr := (mem_filter.mp hp).2
  have h1 := pointwise (atom_or h p pr) (first_quotient hn pr up hv he)
  have h2 := mul_le_mul_of_nonneg_right h1 (log_natCast_nonneg p)
  linarith only [h2]

/-- This is the entire estimate needed from the two six-sheeted tests. -/
def SignedBound : Prop :=
  ∀ {n U V : ℕ} (X : ℤ), X.natAbs = U → (X - 1).natAbs = V →
    1 < U → 0 < V → U ∣ n.factorial → V ∣ n.factorial →
    27 ≤ log U → total n U V ≤ 1/3 * log U + 5

theorem finish (bound : SignedBound)
    {U V n : ℕ} (hn : 49152 ≤ n) (hv : 0 < V) (h : U = V + 1) (he : 4 * (U * V) = n.factorial) :
    0.46 * log ((U : ℝ) * V) ≤ 1/3 * log ((U : ℝ) * V) +
      cost n + 16 := by
  have hu : 1 < U := by omega
  have hu' : 0 < U := by omega
  have hpos := cost_nonneg n
  have hd : U * V ∣ n.factorial := he ▸ dvd_mul_left (U * V) 4
  have du := (dvd_mul_right U V).trans hd
  have dv := (dvd_mul_left V U).trans hd
  have hp := paired hn he hv h du dv
  rw [log_mul (by positivity) (by positivity)] at hp ⊢
  by_cases small : log U + log V ≤ 60
  · linarith only [hpos, small]
  have le : log V ≤ log U :=
    log_le_log (by positivity) (by exact_mod_cast show V ≤ U from by omega)
  have le' : log U ≤ log 2 + log V := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast show U ≤ 2 * V from by omega)
  have big : 27 ≤ log V := by linarith only [small, le', log_two_lt_d9]
  have v2 : 1 < V := by
    by_contra bad
    have e : V = 1 := by omega
    norm_num [e] at big
  have pos := bound U (by simp) (by omega) hu hv du dv (big.trans le)
  have neg := bound (-(V : ℤ)) (by simp) (by omega) v2 hu' dv du big
  linarith only [hp, pos, neg]

end
end Brocard.FiberCalc
