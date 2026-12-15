module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Brocard.Kernel
open Finset Real
noncomputable section
private def ls (n : ℕ) : ℝ := ∑ i ∈ range n, log (↑i + 1)

private lemma tangent (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    v * (log u - log v) ≤ u - v := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hv.le
  rwa [mul_sub v (u / v), mul_div_cancel₀ _ hv.ne', mul_one] at h'

private lemma ls_nat (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) * log n - n + 1 ≤ ls n ∧
    ls n ≤ (n:ℝ) * log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [ls]
  | succ n hn ih =>
    have hn' : 0 < (n:ℝ) := by positivity
    have hs : ls (n+1) = ls n + log (↑n + 1) := by simp [ls, sum_range_succ]
    rw [hs, Nat.cast_succ]
    constructor
    · linarith [ih.1, tangent (n+1) n (by positivity) hn']
    · linarith [ih.2, tangent n (n+1) hn' (by positivity)]

private lemma ls_floor (x : ℝ) (hx : 1 ≤ x) :
    x * log x - x - log x ≤ ls ⌊x⌋₊ ∧
    ls ⌊x⌋₊ ≤ x * log x - x + 1 + log x := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn' : 0 < (n:ℝ) := by positivity
  have hx' : 0 < x := by linarith
  have hnx : (n:ℝ) ≤ x := Nat.floor_le hx'.le
  have hxn : x ≤ (n:ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hl := Real.log_le_log hn' hnx
  obtain ⟨hlow,hup⟩ := ls_nat n hn
  change _ ≤ ls n ∧ ls n ≤ _
  constructor
  · linarith [tangent x n hx' hn', mul_le_mul_of_nonneg_right hxn (log_nonneg hx)]
  · linarith [tangent n x hn' hx', mul_le_mul_of_nonneg_right hnx (log_natCast_nonneg n)]

private lemma fdiv (x : ℝ) (hx : 0 ≤ x) (d : ℕ) (hd : 0 < d) :
    ⌊x / d⌋₊ = ⌊x⌋₊ / d := by
  refine eq_of_forall_le_iff fun m => ?_
  rw [Nat.le_div_iff_mul_le hd, Nat.le_floor_iff (by positivity), Nat.le_floor_iff hx,
    le_div_iff₀ (by positivity), Nat.cast_mul]

private lemma ls_von (n m : ℕ) (hm : m ≤ n) :
    ls m = ∑ d ∈ Icc 1 n, ↑(m / d) * ArithmeticFunction.vonMangoldt d := by
  unfold ls
  calc
    _ = ∑ i ∈ range m, ∑ d ∈ Icc 1 n,
        if d ∣ i + 1 then ArithmeticFunction.vonMangoldt d else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have hil : i < m := mem_range.mp hi
      have he : (Icc 1 n).filter (fun d => d ∣ i+1) = (i+1).divisors := by
        ext d
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · exact fun h => ⟨h.2, by omega⟩
        · rintro ⟨hd,_⟩
          have hp := Nat.pos_of_dvd_of_pos hd (by omega)
          have hq := Nat.le_of_dvd (by omega) hd
          exact ⟨⟨hp, by omega⟩,hd⟩
      rw [← sum_filter, he, ArithmeticFunction.vonMangoldt_sum, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]


def W (m : ℕ) : ℝ :=
  1.30 * m - ↑(m/2) - 2.21 * ↑(m/3) - 0.40 * ↑(m/4) +
    0.16 * ↑(m/6) + 0.12 * ↑(m/12)

lemma W_nonneg (m : ℕ) : 0 ≤ W m := by
  have a : m = m%12 + 12*(m/12) := by omega
  have b : m/2 = (m%12)/2 + 6*(m/12) := by omega
  have c : m/3 = (m%12)/3 + 4*(m/12) := by omega
  have d : m/4 = (m%12)/4 + 3*(m/12) := by omega
  have e : m/6 = (m%12)/6 + 2*(m/12) := by omega
  have lo : ∀ i : Fin 12, 100*(i.val/2) + 221*(i.val/3) + 40*(i.val/4)
      ≤ 130*i.val + 16*(i.val/6) := by decide
  have z := lo ⟨m%12, by omega⟩
  dsimp only at z
  have y : 100*(m/2) + 221*(m/3) + 40*(m/4) ≤ 130*m + 16*(m/6) + 12*(m/12) := by omega
  have y' : 100*(↑(m/2):ℝ) + 221*↑(m/3) + 40*↑(m/4)
      ≤ 130*(m:ℝ) + 16*↑(m/6) + 12*↑(m/12) := by exact_mod_cast y
  unfold W
  linarith only [y']

def cost (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n, W (n/d) * ArithmeticFunction.vonMangoldt d

lemma cost_nonneg (n : ℕ) : 0 ≤ cost n :=
  sum_nonneg fun _ _ => mul_nonneg (W_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

private lemma expand_cost (n : ℕ) :
    cost n = 1.30 * ls n - ls (n/2) - 2.21 * ls (n/3) - 0.40 * ls (n/4)
      + 0.16 * ls (n/6) + 0.12 * ls (n/12) := by
  unfold cost
  rw [ls_von n n le_rfl, ls_von n (n/2) (Nat.div_le_self _ _),
      ls_von n (n/3) (Nat.div_le_self _ _), ls_von n (n/4) (Nat.div_le_self _ _),
      ls_von n (n/6) (Nat.div_le_self _ _), ls_von n (n/12) (Nat.div_le_self _ _)]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [W, Nat.div_div_eq_div_mul, Nat.mul_comm d]
  ring

private lemma scaled (x : ℝ) (d : ℕ) (hd : 1 ≤ d) (hx : ↑d ≤ x) :
    x / d * (log x - log d) - x / d - log x ≤ ls (⌊x⌋₊ / d) ∧
    ls (⌊x⌋₊ / d) ≤ x / d * (log x - log d) - x / d + 1 + log x := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hx' : 0 < x := hd'.trans_le hx
  have h := ls_floor (x/d) ((one_le_div hd').mpr hx)
  rw [log_div hx'.ne' hd'.ne', fdiv x hx'.le d hd] at h
  constructor <;> linarith [log_natCast_nonneg d]


private lemma three_lt : log 3 < 1.10 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 3^12 / 2^19 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h
  norm_num at h
  linarith only [h, log_two_lt_d9]

lemma cost_upper (n : ℕ) (hn : 49152 ≤ n) :
    cost n ≤ 1.23 * n + 6 * (1 + log n) := by
  have h : (49152:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := (ls_floor n (by linarith)).2
  have h2 := (scaled n 2 (by decide) (by norm_num; linarith)).1
  have h3 := (scaled n 3 (by decide) (by norm_num; linarith)).1
  have h4 := (scaled n 4 (by decide) (by norm_num; linarith)).1
  have h6 := (scaled n 6 (by decide) (by norm_num; linarith)).2
  have h12 := (scaled n 12 (by decide) (by norm_num; linarith)).2
  have e4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]
  have e6 : log 6 = log 2 + log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num, log_mul (by norm_num) (by norm_num)]
  have e12 : log 12 = 2 * log 2 + log 3 := by
    rw [show (12:ℝ) = 4*3 by norm_num, log_mul (by norm_num) (by norm_num), e4]
  norm_num only [Nat.cast_ofNat, Nat.floor_natCast, e4, e6, e12] at h1 h2 h3 h4 h6 h12
  rw [expand_cost]
  linarith only [h1, h2, h3, h4, h6, h12, log_natCast_nonneg n, h,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left three_lt.le (Nat.cast_nonneg n)]

end
end Brocard.Kernel
