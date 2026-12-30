module
public import Ft.Terminal

@[expose] public section
namespace FT

open Real

/- X and Y are the corrected first factors at consecutive steps.
   A gain of 1/(6b) in L Y absorbs the possible decrease in W. -/
private theorem propagate_product (L b V W X Y : ℝ)
    (pl : 0 < L) (pb : 0 < b) (hv : 1 < V) (hw : 2 < W)
    (gain : 1/6 ≤ b * (L*Y-X)) (err : -(25/12) ≤ b * (W-L*V))
    (prev : 1/8 < X*V) : 1/8 < Y*W := by
  have pv : 0 < V := by linarith only [hv]
  have pw : 0 < W := by linarith only [hw]
  have h₁ := mul_le_mul_of_nonneg_right gain pv.le
  have h₂ := mul_lt_mul_of_pos_left prev pb
  have h₃ : b/8 + 1/6 < b*L*Y*V := by linarith only [h₁, h₂, hv]
  have h₄ := mul_lt_mul_of_pos_right h₃ pw
  apply (mul_lt_mul_iff_right₀ (show 0 < b*L*V by positivity)).mp
  linarith only [h₄, err, hw]

private theorem propagate_lower (L b c : ℝ) (hL : 3.7 < L) (hb : 6 ≤ b)
    (hc : 1 ≤ c) (hcb : c < b) : 1 < log b - log c/L := by
  have hbb : 1.38 < log b := by
    have hm := log_le_log (show (0:ℝ) < 2^2 by norm_num) (show (2:ℝ)^2 ≤ b by linarith only [hb])
    rw [log_pow] at hm
    push_cast at hm
    linarith only [hm, log_two_gt_d9]
  have hmul := mul_lt_mul_of_pos_right hL (show 0 < log b - 1 by linarith only [hbb])
  have hlt := log_le_log (show 0 < c by linarith only [hc]) hcb.le
  have hdiv : log c/L < log b - 1 := by
    apply (div_lt_iff₀ (show 0 < L by linarith only [hL])).2
    linarith only [hmul, hlt, hbb]
  linarith only [hdiv]

/-- The corrected product stays above one eighth after one recurrence step. -/
theorem propagate (L a b c : ℝ) (hL : 3.7 < L) (hb : 6 ≤ b) (hc : 1 ≤ c)
    (hcb : c < b) (ha : 6 * L * b < a)
    (elo : -(25/12)/b ≤ Real.log a + Real.log c - (L+1/L)*Real.log b)
    (ehi : Real.log a + Real.log c - (L+1/L)*Real.log b ≤ 1/(b-1))
    (prev : 1/8 < (Real.log c - Real.log b/L - (5/3)/b)*(Real.log b - Real.log c/L)) :
    1/8 < (Real.log b - Real.log a/L - (5/3)/a)*(Real.log a - Real.log b/L) := by
  have pl : 0 < L := by linarith only [hL]
  have pb : 0 < b := by linarith only [hb]
  have pa : 0 < a := lt_trans (by positivity) ha
  have hv := propagate_lower L b c hL hb hc hcb
  let E := log a + log c - (L+1/L)*log b
  have hdiff : log a - log b/L - L*(log b - log c/L) = E := by
    unfold E
    rw [mul_sub, mul_div_cancel₀ _ pl.ne']
    ring
  have hw : 2 < log a - log b/L := by
    have he : -(1/2) ≤ E := le_trans ((le_div_iff₀ pb).2 (by linarith only [hb])) elo
    linarith only [hdiff, he, mul_lt_mul_of_pos_left hv pl, hL]
  refine propagate_product L b _ _ _ _ pl pb hv hw ?_ ?_ prev
  · have hcorr : b*((5/3)/a*L) ≤ 5/18 := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      exact (div_le_iff₀ pa).2 (by linarith only [ha])
    have hu : b*E ≤ 6/5 := by
      apply (mul_le_mul_of_nonneg_left ehi pb.le).trans
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (show 0 < b-1 by linarith only [hb])).2 (by linarith only [hb])
    have hgain : L*(log b - log a/L - (5/3)/a) - (log c - log b/L - (5/3)/b) =
        (5/3)/b - E - (5/3)/a*L := by
      unfold E
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ pl.ne']
      ring
    rw [hgain, mul_sub, mul_sub, mul_div_cancel₀ _ pb.ne']
    linarith only [hcorr, hu]
  · rw [hdiff, mul_comm]
    exact (div_le_iff₀ pb).1 elo

end FT
