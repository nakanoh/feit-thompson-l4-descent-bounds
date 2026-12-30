module
public import Ft.Depth
public import Ft.Growth
public import Ft.Main
@[expose] public section
namespace FT
open Real

theorem depthIncreasing {p : ℕ} (hp7 : 7 ≤ p) (s : ℕ) (hs : 1 ≤ s) :
    depthExponent p s < depthExponent p (s+1) := by
  obtain ⟨hl,_,_,e⟩ := lamFacts hp7
  obtain ⟨hr,hrl⟩ := depthExponent_bounds hp7 s hs
  have h7 : (7:ℝ) ≤ p := by exact_mod_cast hp7
  have lr : 1 / lam p < depthExponent p s := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have pos : 0 < depthExponent p s := by linarith
  have eq : depthExponent p (s+1) = (p:ℝ)-3-1/depthExponent p s := by
    cases s with
    | zero => omega
    | succ i => rfl
  rw [eq,← e,lt_sub_comm,div_lt_iff₀ pos]
  have cancel : lam p * (1 / lam p) = 1 := by
    have : 0 < lam p := by linarith
    field_simp
  nlinarith only [cancel,mul_pos (sub_pos.mpr hrl) (sub_pos.mpr lr)]

/-- Convert the logarithmic refinement to the two real power bounds of C. -/
theorem depthPowers {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hne : y 0 ≠ 0) :
    ((y n).natAbs:ℝ) < ((y (n-1)).natAbs:ℝ) ^ depthExponent p (n-1) ∧
    ((p:ℝ)-1)^(((p:ℝ)-9/2)^(n-2)) ≤ ((y n).natAbs:ℝ) := by
  have hn := h.len
  have nz (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ n) : (0:ℝ) < (y i).natAbs := by
    exact_mod_cast (Int.natAbs_pos.mpr (h.nz i hi hj))
  have pos := nz (n-1) (by omega) (by omega)
  refine ⟨?_,depthGrowth h hp hp7 hne⟩
  apply (log_lt_log_iff (nz n (by omega) le_rfl) (rpow_pos_of_pos pos _)).mp
  rw [log_rpow pos]
  exact depthBound h hp hp7 hne

theorem zeroPower {p q k : ℕ} (hp7 : 7 ≤ p) (hq : 1 < q) (hk : 1 ≤ k)
    (hg : gap p q k < 0) : (k:ℝ)^lam p < (q:ℝ) := by
  have pq : (1:ℝ) < q := by exact_mod_cast hq
  have pk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have pl : 0 < lam p := lt_trans (by norm_num) (lamFacts hp7).1
  have hlog : log k < log q / lam p := by
    by_contra! he
    exact hg.not_ge (mul_nonneg (sub_nonneg.mpr he) (log_pos pq).le)
  apply (log_lt_log_iff (rpow_pos_of_pos pk _) (by linarith)).mp
  rw [log_rpow pk,mul_comm]
  exact (lt_div_iff₀ pl).mp hlog

end FT
