module
public import Ft.Central
public import Ft.Initial
public import Ft.Propagate
public import Ft.Translate
public import Ft.Zero
public import Ft.Step
@[expose] public section
namespace FT
open Real

/-- A strengthened product inequality which survives an arbitrary number of steps. -/
private theorem positiveInv {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hne : y 0 ≠ 0) (i : ℕ) (hi : 1 ≤ i) (hj : i+1 ≤ n) :
    6 ≤ (y (i+1)).natAbs ∧
    1/8 < (log (y i).natAbs - log (y (i+1)).natAbs/lam p - (5/3)/((y (i+1)).natAbs:ℝ))*
      (log (y (i+1)).natAbs - log (y i).natAbs/lam p) := by
  induction i, hi using Nat.le_induction with
  | base => exact initial h hp hp7 hne
  | succ i hi ih =>
    obtain ⟨hb,hinv⟩ := ih (by omega)
    have hc : 1 ≤ (y i).natAbs := Int.natAbs_pos.mpr (h.nz _ hi (by omega))
    have hcb := h.inc _ hi (by omega)
    have hba := h.inc (i+1) (by omega) (by omega)
    obtain ⟨ha,elo,ehi⟩ := localStep h hp hp7 hi hj hb
    exact ⟨hb.trans hba.le,propagate _ _ _ _ (lamFacts hp7).1 (by exact_mod_cast hb)
      (by exact_mod_cast hc) (by exact_mod_cast hcb) ha elo ehi hinv⟩

theorem positiveGap {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hne : y 0 ≠ 0) :
    1/8 < gap p (y n).natAbs (y (n-1)).natAbs := by
  have hn := h.len
  have hin := positiveInv h hp hp7 hne (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hin
  have inc := h.inc (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at inc
  obtain ⟨hb,prod⟩ := hin
  let B : ℝ := (y n).natAbs
  let C : ℝ := (y (n-1)).natAbs
  have hc : 1 ≤ C := by
    unfold C
    exact_mod_cast (show 1 ≤ (y (n-1)).natAbs from Int.natAbs_pos.mpr (h.nz _ (by omega) (by omega)))
  have cb : C < B := by unfold C B; exact_mod_cast inc
  have lc := Real.log_nonneg hc
  have lb := Real.log_lt_log (show 0 < C by linarith) cb
  have lp := (lamFacts hp7).1
  have lc' : log C / lam p ≤ log C := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have bp : 0 < B := by linarith
  have pl : 0 < lam p := by linarith
  have pos : 0 < log B - log C / lam p := by linarith
  have a : 0 < log C - log B/lam p - (5/3)/B :=
    pos_of_mul_pos_left (lt_trans (by norm_num) prod) pos.le
  apply prod.trans_le
  unfold gap
  apply mul_le_mul (sub_le_self _ (by positivity)) (sub_le_self _ (div_nonneg lc pl.le)) pos.le
  exact a.le.trans (sub_le_self _ (by positivity))

/-- The terminal alternative holds for every valid path. -/
theorem classify (p q k n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq : p < q)
    (hk : 1 ≤ k) (y : ℕ → ℤ) (h : Path p n y) (hyq : y n = (q:ℤ))
    (hyk : y (n-1) = -(k:ℤ)) :
    (y 0 = 0 ∧ gap p q k < 0 ∧
      ∃ N : ℕ, 1 < N ∧ N < q ∧ N ∣ q ∧ (3 ≤ n → N = (center y n).natAbs)) ∨
    (y 0 ≠ 0 ∧ 1/8 < gap p q k) := by
  by_cases hz : y 0 = 0
  · refine Or.inl ⟨hz, ?_, properCenter p q k n hp hp7 hq hk y h hyq hyk hz⟩
    simpa [hyq,hyk] using zeroGap p n hp hp7 y h hz
  · exact Or.inr ⟨hz,by simpa [hyq,hyk] using positiveGap h hp hp7 hz⟩

theorem primeGap (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hk : 1 ≤ k) (hd : (1+(k:ℤ)*q) ∣ P p q) : 1/8 < gap p q k := by
  rcases lt_or_ge k q with hlt|hge
  · obtain ⟨n,y,h,a,b⟩ := descend p q k hp hp7 hq hk hlt hd
    rcases classify p q k n hp hp7 hq hk y h a b with ⟨_,_,N,hN,hNq,d,_⟩|⟨_,r⟩
    · rcases (Nat.dvd_prime hq').mp d with h1|h2 <;> omega
    · exact r
  · exact trivialGap hp7 hq hge
end FT
