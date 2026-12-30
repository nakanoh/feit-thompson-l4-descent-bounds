module
public import Ft.Core
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace FT

open Real

/- The two tangent estimates below bound log b by a linear function of L. -/
private theorem terminal_tangent (b : ℝ) (hb : 0 < b) (n : ℕ) :
    log b ≤ n * log 2 + b / (2 : ℝ)^n - 1 := by
  have h := log_le_sub_one_of_pos (show 0 < b / (2 : ℝ)^n by positivity)
  rw [log_div hb.ne' (by positivity), log_pow] at h
  linarith only [h]

private theorem terminal_short (L b : ℝ) (hl : 3.7 < L) (hb : 6 ≤ b) (h : b < 8*L) :
    log b / L + (5/3) / b < 1 := by
  have pl : 0 < L := by linarith only [hl]
  have pb : 0 < b := by linarith only [hb]
  rcases lt_or_ge b 10 with h₁ | h₁
  · have hu : log b / L < 0.69 := by
      apply (div_lt_iff₀ pl).2
      have hm := log_le_log pb (show b ≤ (2:ℝ)^2 * 3 by linarith only [h₁])
      rw [log_mul (by norm_num) (by norm_num), log_pow] at hm
      push_cast at hm
      linarith only [hm, log_two_lt_d9, log_three_lt_d9, hl]
    have hv : (5/3) / b < 0.28 := (div_lt_iff₀ pb).2 (by linarith only [hb])
    linarith only [hu, hv]
  rcases lt_or_ge b 16 with h₂ | h₂
  · have hu : log b / L < 0.76 := by
      apply (div_lt_iff₀ pl).2
      have hm := log_le_log pb (show b ≤ (2:ℝ)^4 by linarith only [h₂])
      rw [log_pow] at hm
      push_cast at hm
      linarith only [hm, log_two_lt_d9, hl]
    have hv : (5/3) / b < 0.17 := (div_lt_iff₀ pb).2 (by linarith only [h₁])
    linarith only [hu, hv]
  rcases lt_or_ge b 24 with h₃ | h₃
  · have hu : log b / L < 0.87 := by
      apply (div_lt_iff₀ pl).2
      have hm := log_le_log pb (show b ≤ (2:ℝ)^3 * 3 by linarith only [h₃])
      rw [log_mul (by norm_num) (by norm_num), log_pow] at hm
      push_cast at hm
      linarith only [hm, log_two_lt_d9, log_three_lt_d9, hl]
    have hv : (5/3) / b < 0.11 := (div_lt_iff₀ pb).2 (by linarith only [h₂])
    linarith only [hu, hv]
  have hu : log b / L < 0.92 := by
    apply (div_lt_iff₀ pl).2
    have hm := terminal_tangent b pb 5
    push_cast at hm
    linarith only [hm, h, log_two_lt_d9, hl]
  have hv : (5/3) / b < 0.07 := (div_lt_iff₀ pb).2 (by linarith only [h₃])
  linarith only [hu, hv]

private theorem terminal_second (L b c : ℝ) (hl : 3.7 < L) (hb : 6 ≤ b) (hc : 2 ≤ c)
    (hcb : c < b) : 0.729 * log b < log b - log c/L := by
  have hpos : 0 < log b := log_pos (by linarith only [hb])
  have hmul := mul_lt_mul_of_pos_right hl hpos
  have hlt := log_le_log (show 0 < c by linarith only [hc]) hcb.le
  have hcut : log c / L < 0.271 * log b := by
    apply (div_lt_iff₀ (show 0 < L by linarith only [hl])).2
    linarith only [hlt, hpos, hmul]
  linarith only [hcut]

private theorem terminal_product (u v : ℝ) (hu : 0.097 < u) (hv : 1.3 < v) :
    1 / 8 < u*v := by
  have hm := mul_lt_mul_of_pos_right hu (show 0 < v by linarith only [hv])
  linarith only [hm, hv]

private theorem terminal_scaled (u v L : ℝ) (pl : 0 < L)
    (hu : 0.186 < u*L) (hv : 0.676 < v/L) : 1 / 8 < u*v := by
  have hm := mul_lt_mul_of_pos_right hu (show 0 < v/L by linarith only [hv])
  rw [mul_assoc, mul_div_cancel₀ v pl.ne'] at hm
  linarith only [hm, hv]

private theorem terminal_scaled_two (u v L : ℝ) (pl : 0 < L)
    (hu : 0.5 < u*L) (hv : 0.29 < v/L) : 1 / 8 < u*v := by
  have hm := mul_lt_mul_of_pos_right hu (show 0 < v/L by linarith only [hv])
  rw [mul_assoc, mul_div_cancel₀ v pl.ne'] at hm
  linarith only [hm, hv]

private theorem terminal_high (L b c : ℝ) (hl : 3.7 < L) (hc : 3 ≤ c)
    (h : 8*L ≤ b) (hu : log b ≤ (L + 1/L - 1)*log c + log (3/2)) :
    0.186 < (log c - log b/L - (5/3)/b)*L := by
  have pl : 0 < L := by linarith only [hl]
  have pb : 0 < b := by linarith only [h, hl]
  have hlog : 1.098 < log c := by
    linarith only [log_three_gt_d9, log_le_log (show (0:ℝ) < 3 by norm_num) hc]
  have hratio : 1 / L < (0.271 : ℝ) := (div_lt_iff₀ pl).2 (by linarith only [hl])
  have hm := mul_lt_mul_of_pos_right hratio (show 0 < log c by linarith only [hlog])
  have he : (5/3)/b * L ≤ 5/24 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ pb).2 (by linarith only [h])
  rw [Real.log_div (by norm_num) (by norm_num)] at hu
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ pl.ne']
  linarith only [hu, he, hm, hlog, log_three_lt_d9, log_two_gt_d9]

private theorem terminal_high_two (L b : ℝ) (hl : 7 < L)
    (hu : log b ≤ (L + 1/L + 1)*log 2 - log 11)
    (ht : 0.4 ≤ log b/L) (hb : 11 ≤ b) :
    0.5 < (log 2 - log b/L - (5/3)/b)*L := by
  have pl : 0 < L := by linarith only [hl]
  have pb : 0 < b := by linarith only [hb]
  have hlarge : 2*L < b := by
    have hm := terminal_tangent b pb 4
    push_cast at hm
    linarith only [hm, hl, (le_div_iff₀ pl).1 ht, log_two_lt_d9]
  have he : (5/3)/b * L ≤ 5/6 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ pb).2 (by linarith only [hlarge])
  have hlog : 2.19 < log 11 := by
    have hm := log_le_log (show (0:ℝ) < 3^2 by norm_num) (show (3:ℝ)^2 ≤ 11 by norm_num)
    rw [log_pow] at hm
    push_cast at hm
    linarith only [hm, log_three_gt_d9]
  have hratio : 1 / L < (0.143 : ℝ) := (div_lt_iff₀ pl).2 (by linarith only [hl])
  have hm := mul_lt_mul_of_pos_right hratio (log_pos (show (1:ℝ) < 2 by norm_num))
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ pl.ne']
  linarith only [hu, he, hm, hlog, log_two_lt_d9]

/-- Uniform product bound at the first increasing step of the reversed path. -/
theorem terminal (L b c : ℝ) (hl : 3.7 < L) (hb : 6 ≤ b) (hc : 2 ≤ c)
    (hcb : c < b)
    (cases : (3 ≤ c ∧ Real.log b ≤ (L + 1/L - 1)*Real.log c + Real.log (3/2)) ∨
      (c = 2 ∧ 7 < L ∧ 11 ≤ b ∧ L < b ∧
        Real.log b ≤ (L + 1/L + 1)*Real.log c - Real.log 11)) :
    1/8 < (Real.log c - Real.log b/L - (5/3)/b)*(Real.log b - Real.log c/L) := by
  have pl : 0 < L := by linarith only [hl]
  have pb : 0 < b := by linarith only [hb]
  have hv := terminal_second L b c hl hb hc hcb
  have hv' : 1.3 < log b - log c/L := by
    have hm := log_le_log (show (0:ℝ) < 2*3 by norm_num) (show (2:ℝ)*3 ≤ b by linarith only [hb])
    rw [log_mul (by norm_num) (by norm_num)] at hm
    linarith only [hv, hm, log_two_gt_d9, log_three_gt_d9]
  rcases cases with ⟨h₃,hu⟩ | ⟨rfl,h₇,hb',_,hu⟩
  · have hlog : 1.098 < log c := by
      linarith only [log_three_gt_d9, log_le_log (show (0:ℝ) < 3 by norm_num) h₃]
    rcases lt_or_ge b (8*L) with h | h
    · exact terminal_product _ _ (by linarith only [hlog, terminal_short L b hl hb h]) hv'
    rcases lt_or_ge (log b/L) 0.93 with ht | ht
    · have he : (5/3)/b < 0.057 := (div_lt_iff₀ pb).2 (by linarith only [hl, h])
      exact terminal_product _ _ (by linarith only [hlog, ht, he]) hv'
    apply terminal_scaled _ _ L pl (terminal_high L b c hl h₃ h hu)
    exact (lt_div_iff₀ pl).2 (by linarith only [hv, (le_div_iff₀ pl).1 ht, pl])
  · rcases lt_or_ge (log b/L) 0.4 with ht | ht
    · have he : (5/3)/b < 0.152 := (div_lt_iff₀ pb).2 (by linarith only [hb'])
      exact terminal_product _ _ (by linarith only [log_two_gt_d9, ht, he]) hv'
    apply terminal_scaled_two _ _ L pl (terminal_high_two L b h₇ hu ht hb')
    exact (lt_div_iff₀ pl).2 (by linarith only [hv, (le_div_iff₀ pl).1 ht, pl])

end FT
