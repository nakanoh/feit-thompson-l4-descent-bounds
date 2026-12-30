module
public import Ft.Terminal
public import Ft.Bounds
public import Ft.Size

@[expose] public section
namespace FT

open Real

private theorem initialLarge {p : ℕ} {w b c : ℝ} (hc : 3 ≤ c) (hw : c ≤ w)
    (hb : 0 < b) (hu : (1+w*c)*(1+c*b)*(c-1) ≤ c^p) :
    log b ≤ ((p:ℝ)-3-1)*log c + log (3/2) := by
  have pc : 0 < c := by linarith only [hc]
  have t : c^2*(c*b) ≤ (1+w*c)*(1+c*b) := by
    apply mul_le_mul _ _ (by positivity) (by linarith [mul_pos (show 0 < w by linarith) pc])
    · nlinarith only [mul_le_mul_of_nonneg_right hw pc.le]
    · linarith
  have ht : c^4*b ≤ 3/2*c^p := by
    have h₁ := mul_le_mul_of_nonneg_right t (show 0 ≤ c-1 by linarith only [hc])
    have h₂ := mul_le_mul_of_nonneg_left (show c ≤ 3/2*(c-1) by linarith only [hc])
      (show 0 ≤ c^2*(c*b) by positivity)
    linarith only [h₁,h₂,hu]
  have hlog := log_le_log (by positivity) ht
  rw [log_mul (by positivity) hb.ne', log_pow, log_mul (by norm_num) (by positivity),
    log_pow] at hlog
  push_cast at hlog
  linarith only [hlog]

private theorem initialTwo {p : ℕ} {w b c : ℝ} (hc : c = 2) (hw : 11 ≤ w)
    (hb : 0 < b) (hu : (1+w*c)*(1+c*b)*(c-1) ≤ c^p) :
    log b ≤ ((p:ℝ)-3+1)*log c - log 11 := by
  have pc : 0 < c := by linarith only [hc]
  have t : 11*c*(c*b) ≤ (1+w*c)*(1+c*b) := by
    apply mul_le_mul _ _ (by positivity) (by linarith [mul_pos (show 0 < w by linarith) pc])
    · linarith only [mul_le_mul_of_nonneg_right hw pc.le]
    · linarith
  have ht : 11*(c^2*b) ≤ c^p := by
    rw [show c-1 = 1 by linarith only [hc], mul_one] at hu
    linarith only [t, hu]
  have hlog := log_le_log (by positivity) ht
  rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) hb.ne', log_pow,
    log_pow] at hlog
  push_cast at hlog
  linarith only [hlog]

theorem initial {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y) (hp : p.Prime)
    (hp7 : 7 ≤ p) (hne : y 0 ≠ 0) :
    6 ≤ (y 2).natAbs ∧
      1/8 < (Real.log (y 1).natAbs - Real.log (y 2).natAbs/lam p - (5/3)/((y 2).natAbs:ℝ))*
        (Real.log (y 2).natAbs - Real.log (y 1).natAbs/lam p) := by
  have hw := h.stop.resolve_left hne
  have hn := h.len
  have hcb := h.inc 1 le_rfl (by omega)
  have ht := signedEq h (i := 0) hn
  obtain ⟨hc,hb,htwo⟩ := posSize p hp hp7 (y 0) (y 1) (y 2) hw
    (h.nz 1 le_rfl (by omega)) hcb ht
  obtain ⟨hl,hll,hlu,he⟩ := lamFacts hp7
  have hu := (polyBounds hp hp7 (y 1) hc).2
  rw [← ht] at hu
  simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] at hu
  have hb' : (6:ℝ) ≤ (y 2).natAbs := by exact_mod_cast hb
  have hcb' : ((y 1).natAbs:ℝ) < (y 2).natAbs := by exact_mod_cast hcb
  have pb : (0:ℝ) < (y 2).natAbs := by linarith only [hb']
  refine ⟨hb, terminal _ _ _ hl hb' (by exact_mod_cast hc) hcb' ?_⟩
  rw [he]
  rcases (show 3 ≤ (y 1).natAbs ∨ (y 1).natAbs = 2 by omega) with h3 | h2
  · have h3' : (3:ℝ) ≤ (y 1).natAbs := by exact_mod_cast h3
    exact Or.inl ⟨h3', initialLarge (w := (y 0).natAbs) h3' (by exact_mod_cast hw) pb hu⟩
  · obtain ⟨hp11,ha,hb11⟩ := htwo h2
    have h2' : ((y 1).natAbs:ℝ) = 2 := by exact_mod_cast h2
    have hp' : (11:ℝ) ≤ p := by exact_mod_cast hp11
    have hw' : (11:ℝ) ≤ (y 0).natAbs := by exact_mod_cast hp11.trans ha
    have hpb : (p:ℝ) ≤ (y 2).natAbs := by exact_mod_cast hb11
    exact Or.inr ⟨h2', by linarith only [hp',hll], hp'.trans hpb, by linarith only [hpb,hlu],
      initialTwo h2' hw' pb hu⟩

end FT
