module
public import Ft.Bounds

@[expose] public section
namespace FT

open Real

private theorem stepGrowth {p : ℕ} (hp : 7 ≤ p) (a b c : ℝ)
    (hb : 6 ≤ b) (hc : 1 ≤ c) (hcb : c+1 ≤ b) (hba : b < a)
    (hlo : b^p ≤ (1+c*b)*(1+b*a)*(b+1)) :
    6 * lam p * b < a := by
  have pb : 0 < b := by linarith only [hb]
  have pa : 0 < a := by linarith only [hba, hb]
  have pc : 0 < c := by linarith only [hc]
  have hpow : 9 * lam p < b^(p-5) := calc
    9 * lam p < 9 * ((p : ℝ) - 3) := by linarith only [(lamFacts hp).2.2.1]
    _ ≤ 6^(p-5) := (powerSix p hp).1
    _ ≤ b^(p-5) := by gcongr
  have h₀ := mul_lt_mul_of_pos_right hpow (show 0 < b^5 by positivity)
  rw [← pow_add, show p-5+5=p by omega] at h₀
  have h₁ : 1+c*b ≤ b^2 := by
    linarith only [mul_le_mul_of_nonneg_right hcb pb.le, hb]
  have h₂ : 1+b*a ≤ (7/6)*b*a := by
    linarith only [mul_le_mul_of_nonneg_right hb pa.le, hb, hba]
  have h₃ : b+1 ≤ (7/6)*b := by linarith only [hb]
  have h₄ : b^p ≤ b^2*((7/6)*b*a)*((7/6)*b) :=
    hlo.trans (by gcongr)
  apply (mul_lt_mul_iff_right₀ (show 0 < b^4 by positivity)).mp
  linarith only [h₀, h₄, show 0 < b^4*a by positivity]

private theorem stepLog {x : ℝ} (h : 0 < x) :
    log (1+x) ≤ log x + 1/x := by
  have t := Real.log_le_sub_one_of_pos (show 0 < (1+x)/x by positivity)
  rw [log_div (by positivity) h.ne', add_div, div_self h.ne'] at t
  linarith only [t]

private theorem stepLower {p : ℕ} (a b c : ℝ) (ha : 12 ≤ a) (pb : 0 < b) (hc : 1 ≤ c)
    (hlo : b^p ≤ (1+c*b)*(1+b*a)*(b+1)) :
    -(25/12)/b ≤ log a + log c - ((p:ℝ)-3)*log b := by
  have pa : 0 < a := by linarith only [ha]
  have pc : 0 < c := by linarith only [hc]
  have h₀ := log_le_log (show 0 < b^p by positivity) hlo
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    add_comm b 1] at h₀
  have h₁ := stepLog (show 0 < c*b by positivity)
  have h₂ := stepLog (show 0 < b*a by positivity)
  rw [log_mul pc.ne' pb.ne'] at h₁
  rw [log_mul pb.ne' pa.ne'] at h₂
  have h₃ : 1/(c*b) ≤ 1/b := by
    apply (div_le_div_iff₀ (by positivity) pb).2
    linarith only [mul_le_mul_of_nonneg_right hc pb.le]
  have h₄ : 1/(b*a) ≤ (1/12)/b := by
    apply (div_le_div_iff₀ (by positivity) pb).2
    linarith only [mul_le_mul_of_nonneg_right ha pb.le]
  rw [show -(25/12)/b = -(1/b + 1/b + (1/12)/b) by ring]
  linarith only [h₀, h₁, h₂, h₃, h₄, stepLog pb]

private theorem stepUpper {p : ℕ} (a b c : ℝ) (pa : 0 < a) (hb : 6 ≤ b) (pc : 0 < c)
    (hhi : (1+c*b)*(1+b*a)*(b-1) ≤ b^p) :
    log a + log c - ((p:ℝ)-3)*log b ≤ 1/(b-1) := by
  have pb : 0 < b := by linarith only [hb]
  have pm : 0 < b-1 := by linarith only [hb]
  have hx : c*b*(b*a)*(b-1) ≤ b^p := by
    apply le_trans _ hhi
    gcongr <;> linarith
  have h₀ := log_le_log (show 0 < c*b*(b*a)*(b-1) by positivity) hx
  rw [log_pow, log_mul (by positivity) pm.ne', log_mul (by positivity) (by positivity),
    log_mul pc.ne' pb.ne', log_mul pb.ne' pa.ne'] at h₀
  have h₁ := stepLog pm
  rw [show 1+(b-1)=b by ring] at h₁
  linarith only [h₀, h₁]

/-- Growth and explicit two-sided logarithmic error for a noninitial step. -/
theorem localStep {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y) (hp : p.Prime)
    (hp7 : 7 ≤ p) {i : ℕ} (hi : 1 ≤ i) (hj : i+2 ≤ n) (hb : 6 ≤ (y (i+1)).natAbs) :
    6 * lam p * ((y (i+1)).natAbs:ℝ) < (y (i+2)).natAbs ∧
    -(25/12)/((y (i+1)).natAbs:ℝ) ≤ Real.log (y (i+2)).natAbs + Real.log (y i).natAbs -
      (lam p + 1/lam p)*Real.log (y (i+1)).natAbs ∧
    Real.log (y (i+2)).natAbs + Real.log (y i).natAbs -
      (lam p + 1/lam p)*Real.log (y (i+1)).natAbs ≤ 1/(((y (i+1)).natAbs:ℝ)-1) := by
  let a : ℝ := (y (i+2)).natAbs
  let b : ℝ := (y (i+1)).natAbs
  let c : ℝ := (y i).natAbs
  have hb' : 6 ≤ b := by unfold b; exact_mod_cast hb
  have hc : 1 ≤ c := by
    have hn := h.nz i hi (by omega)
    unfold c
    exact_mod_cast (show 1 ≤ (y i).natAbs by omega)
  have hcb : c+1 ≤ b := by unfold c b; exact_mod_cast (Nat.succ_le_of_lt (h.inc i hi (by omega)))
  have hba : b < a := by unfold b a; exact_mod_cast (h.inc (i+1) (by omega) (by omega))
  have he := signedEq h hj
  have hbds := polyBounds hp hp7 (y (i+1)) (by omega)
  rw [← he] at hbds
  simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] at hbds
  have ha := stepGrowth hp7 a b c hb' hc hcb hba hbds.1
  have ha' : 12 ≤ a := by
    linarith only [ha, mul_lt_mul_of_pos_right (lamFacts hp7).1
      (show 0 < b by linarith only [hb']), hb']
  rw [(lamFacts hp7).2.2.2]
  exact ⟨ha, stepLower a b c ha' (by linarith only [hb']) hc hbds.1,
    stepUpper a b c (by linarith only [ha']) hb' (by linarith only [hc]) hbds.2⟩

end FT
