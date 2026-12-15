module

public import Brocard.Sharp
public import Brocard.Windows
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Brocard.Kernel
open Real Brocard.FiberCalc

private lemma fiber_split {n m : ℕ} (hn : 49152 ≤ n)
    (h : n.factorial + 1 = m^2) :
    ∃ U V : ℕ, 0 < V ∧ U = V + 1 ∧ 4 * (U*V) = n.factorial := by
  have hd := Nat.dvd_factorial (show 0 < 2 by decide) (show 2 ≤ n by omega)
  have hodd : Odd m := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨a, ha⟩
    rw [ha, show (a+a)^2 = 4 * a * a by ring] at h
    have he : 2 ∣ 4 * a * a := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) a) a
    omega
  obtain ⟨v,hv⟩ := hodd
  rw [hv, show (2*v+1)^2 = 4*((v+1)*v)+1 by ring] at h
  refine ⟨v+1, v, ?_, rfl, by omega⟩
  by_contra! hc
  simp [show v=0 by omega] at h
  exact n.factorial_ne_zero h

private lemma fiber_tangent (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * log n - n + 1 ≤ log n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have pos : 0 < (n : ℝ) := by positivity
    have g := log_le_sub_one_of_pos (div_pos (show 0 < (n : ℝ) + 1 by positivity) pos)
    rw [log_div (by positivity) pos.ne'] at g
    have step := mul_le_mul_of_nonneg_left g pos.le
    rw [mul_sub (n : ℝ) ((_ + 1) / n), mul_div_cancel₀ _ pos.ne', mul_one] at step
    rw [Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (Nat.cast_ne_zero.mpr n.factorial_ne_zero), Nat.cast_succ]
    linarith only [step, ih]

private lemma log_cut : (10.79 : ℝ) < log 49152 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2^156 / 49152^10 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h
  norm_num at h ⊢
  linarith only [h, log_two_gt_d9]

private lemma log_control {x : ℝ} (hx : 49152 ≤ x) :
    log x ≤ x/1024 + 6 := by
  have pos : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x / 2^10 by positivity)
  rw [log_div pos.ne' (by norm_num), log_pow] at h
  norm_num at h
  linarith only [h, log_two_lt_d9]

theorem fiber_cutoff (cmp : SignedBound) {n m : ℕ}
    (h : n.factorial + 1 = m^2) : n < 49152 := by
  by_contra! hn
  obtain ⟨U,V,hv,h1,he⟩ := fiber_split hn h
  have h2 : 0 < U := by omega
  have hn' : (49152:ℝ) ≤ n := by exact_mod_cast hn
  have hnlog := log_cut.le.trans (log_le_log (by norm_num) hn')
  have hl := mul_le_mul_of_nonneg_left hnlog (Nat.cast_nonneg n)
  have hf := fiber_tangent n (by omega)
  have h4 : (n.factorial:ℝ) = 4 * ((U:ℝ) * V) := by exact_mod_cast he.symm
  rw [h4, log_mul (by norm_num) (by positivity),
    show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat] at hf
  linarith only [hf, hl, hn', log_two_lt_d9, log_control hn', cost_upper _ hn,
    finish cmp hn hv h1 he]

theorem fiber_classification_of_comparison (cmp : SignedBound) (n m : ℕ) :
    n.factorial + 1 = m^2 ↔
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) := by
  constructor
  · intro h
    have hn := fiber_cutoff cmp h
    have uniq : ∀ k : ℕ, n.factorial + 1 = k^2 → m = k :=
      fun _ he => Nat.pow_left_injective (by decide : 2 ≠ 0) (h.symm.trans he)
    rcases Brocard.Cert.small hn h with rfl | rfl | rfl
    · exact .inl ⟨rfl, uniq 5 (by decide)⟩
    · exact .inr (.inl ⟨rfl, uniq 11 (by decide)⟩)
    · exact .inr (.inr ⟨rfl, uniq 71 (by decide)⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide


theorem exact_of_signed (cmp : SignedBound) :
    {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2} = {4, 5, 7} := by
  ext n
  change (∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔ n = 4 ∨ n = 5 ∨ n = 7
  constructor
  · rintro ⟨m, hm⟩
    exact Brocard.Cert.small (fiber_cutoff cmp hm) hm
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨71, by decide⟩

end Brocard.Kernel
