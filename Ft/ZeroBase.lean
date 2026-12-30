module
public import Ft.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace FT.ZeroEnd

open Real

private theorem unit_estimate (b L : ℝ) (hb : 6 ≤ b) (hl : L < b-2) :
    (5/2)*L/b < log b := by
  have pb : 0 < b := by linarith only [hb]
  have ht := log_le_sub_one_of_pos (show 0 < (2*3 : ℝ)/b by positivity)
  rw [log_div (by norm_num) pb.ne', log_mul (by norm_num) (by norm_num)] at ht
  have hlog : 2.79 - (2*3)/b < log b := by
    linarith only [ht, log_two_gt_d9, log_three_gt_d9]
  apply lt_trans _ hlog
  rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ pb]
  linarith only [hb, hl]

private theorem two_estimate (b : ℝ) (hb : 21 ≤ b) :
    (5/2)*lam 7/b < log b - lam 7*log 2 := by
  have pl : lam 7 < 3.733 := by
    have hs : Real.sqrt (12:ℝ) < 3.466 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    unfold lam
    norm_num
    linarith only [hs]
  have pb : 0 < b := by linarith only [hb]
  have h := log_le_sub_one_of_pos (show 0 < ((2:ℝ)^3*3)/21 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_pow] at h
  push_cast at h
  have hlog : 3.035 < log b := by
    linarith only [h, log_le_log (show (0:ℝ) < 21 by norm_num) hb, log_two_gt_d9, log_three_gt_d9]
  have hu : (5/2)*lam 7/b < 0.445 := (div_lt_iff₀ pb).2 (by linarith only [hb, pl])
  linarith only [hu, hlog, mul_lt_mul_of_pos_right pl (log_pos (show (1:ℝ) < 2 by norm_num)),
    log_two_lt_d9]

private theorem poly_lower {p : ℕ} (hp : 7 ≤ p) {b c : ℝ} (hc : 2 ≤ c)
    (he : c^p ≤ (1+c*b)*(c+1)) : 5/8*c^(p-2) ≤ b := by
  have pc : 0 < c := by linarith only [hc]
  have hpow : 32 ≤ c^(p-2) := by
    calc
      (32:ℝ) = 2^5 := by norm_num
      _ ≤ c^5 := pow_le_pow_left₀ (by norm_num) hc _
      _ ≤ c^(p-2) := pow_le_pow_right₀ (by linarith only [hc]) (by omega)
  have hp64 : 64 ≤ c^(p-2)*c := by
    linarith only [mul_le_mul_of_nonneg_right hpow pc.le, hc]
  have ht : c^p = c^(p-2)*c*c := by
    rw [← pow_succ, ← pow_succ, show p-2+1+1 = p by omega]
  by_contra! hh
  have h₁ := mul_lt_mul_of_pos_left hh pc
  have h₂ := mul_lt_mul_of_pos_right h₁ (show 0 < c + 1 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (show c+1 ≤ 3/2*c by linarith only [hc])
    (show 0 ≤ 1 + c * (5/8*c^(p-2)) by positivity)
  rw [ht] at he
  linarith only [he, h₂, h₃, mul_le_mul_of_nonneg_right hp64 pc.le, pc]

private theorem ratio {p m : ℕ} (hm : 7 ≤ m) (hp : m ≤ p)
    {c : ℝ} (hc : 2 ≤ c) (h0 : 13*((m:ℝ)-3) ≤ 5/8*c^(m-2)) :
    13*((p:ℝ)-3) ≤ 5/8*c^(p-2) := by
  have pc : 0 < c := by linarith only [hc]
  induction p, hp using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    rw [show n+1-2 = n-2+1 by omega, pow_succ]
    push_cast
    have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hm.trans hn
    linarith only [hn', ih, mul_le_mul_of_nonneg_left hc
      (show 0 ≤ c^(n-2) by positivity)]

private theorem other_estimate {p : ℕ} (hp : 7 ≤ p) {b c L : ℝ} (hc : 2 ≤ c)
    (hl : L < (p:ℝ)-3) (hh : 5/8*c^(p-2) ≤ b) (h : 9 ≤ p ∨ 3 ≤ c) :
    6 ≤ b ∧ (5/2)*L/b < log b - L*log c := by
  have pc : 0 < c := by linarith only [hc]
  have hr : 13*((p:ℝ)-3) ≤ b := by
    refine le_trans ?_ hh
    rcases h with h|h
    · apply ratio (m := 9) (by decide) h hc
      norm_num
      linarith only [pow_le_pow_left₀ (by norm_num) hc 7]
    · apply ratio (m := 7) (by decide) hp hc
      norm_num
      linarith only [pow_le_pow_left₀ (by norm_num) h 5]
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hb : 6 ≤ b := by linarith only [hp', hr]
  refine ⟨hb, ?_⟩
  have ha : (5/2)*L/b < 1/5 :=
    (div_lt_iff₀ (by linarith only [hb] : 0 < b)).2 (by linarith only [hr, hp', hl])
  have hlog := log_le_log (show 0 < (5:ℝ)/8*c^(p-2) by positivity) hh
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_sub (by omega)] at hlog
  push_cast at hlog
  have ht := one_sub_inv_le_log_of_pos (show 0 < (5:ℝ)/8*c by positivity)
  rw [log_mul (by norm_num) pc.ne'] at ht
  have hi : ((5:ℝ)/8*c)⁻¹ ≤ 4/5 := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith only [hc]
  linarith only [ha, hlog, ht, hi, mul_lt_mul_of_pos_right hl
    (log_pos (show 1 < c by linarith only [hc]))]

private theorem small_center {p b : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {z : ℤ} (hc : z.natAbs = 1) (hb : 1 < b)
    (he : 1 + (z.natAbs : ℤ)*b = P p z) : b+1 = p := by
  rw [hc, Nat.cast_one, one_mul] at he
  rcases Int.natAbs_eq_iff.mp hc with h|h
  · rw [h, Nat.cast_one] at he
    simp [P] at he
    omega
  · rw [h, Nat.cast_one] at he
    have ho := hp.odd_of_ne_two (by omega)
    have ht : P p (-1) * (-1-1) = (-1:ℤ)^p-1 := geom_sum_mul _ _
    rw [ho.neg_one_pow, ← he] at ht
    omega

/-- Lower bound on the initial logarithmic difference at a zero end. -/
theorem firstTwo {p b : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {z : ℤ} (hz : z ≠ 0) (hb : z.natAbs < b)
    (he : 1 + (z.natAbs : ℤ)*b = P p z) :
    6 ≤ b ∧ (5/2)*lam p/b < log b - lam p*log z.natAbs := by
  have hl := (lamFacts hp7).2.2.1
  have hpos := Int.natAbs_pos.mpr hz
  by_cases one : z.natAbs = 1
  · have hu := small_center hp hp7 one (one ▸ hb) he
    have h6 : 6 ≤ b := by omega
    rw [one, Nat.cast_one, log_one, mul_zero, sub_zero]
    refine ⟨h6, unit_estimate _ _ (by exact_mod_cast h6) ?_⟩
    rw [← hu] at hl
    push_cast at hl
    rw [hu] at hl
    linarith only [hl]
  have hc : 2 ≤ z.natAbs := by omega
  have hh := (polyBounds hp hp7 z hc).1
  rw [← he] at hh
  simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast] at hh
  by_cases h : 9 ≤ p ∨ 3 ≤ z.natAbs
  · have hc' : (2:ℝ) ≤ z.natAbs := by exact_mod_cast hc
    have hr := other_estimate hp7 hc' hl (poly_lower hp7 hc' hh)
      (h.imp_right (fun t => by exact_mod_cast t))
    exact ⟨by exact_mod_cast hr.1, hr.2⟩
  push Not at h
  have hp8 : p ≠ 8 := by rintro rfl; exact (by decide : ¬ Nat.Prime 8) hp
  have hp' : p = 7 := by omega
  have hc' : z.natAbs = 2 := by omega
  rw [hp', hc', Nat.cast_ofNat] at hh ⊢
  have hb21 : 21 ≤ b := by
    by_contra! hb'
    have hb20 : (b:ℝ) ≤ 20 := by exact_mod_cast (by omega : b ≤ 20)
    linarith only [hh, hb20]
  exact ⟨by omega, two_estimate b (by exact_mod_cast hb21)⟩

end FT.ZeroEnd
