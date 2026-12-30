module
public import Ft.Main
public import Ft.Residue

@[expose] public section
namespace FT

/-- Identify the polynomial with the exact natural quotient in the upstream statement. -/
theorem quotient (p q : ℕ) (hq : 1 < q) :
    P p q = (((q^p-1)/(q-1) : ℕ) : ℤ) := by
  rw [← geom_sum_mul_of_one_le hq.le p, Nat.mul_div_cancel _ (by omega : 0 < q-1)]
  simp [P]

/-- In the small prime interval the reciprocal test gives an exact list of candidates. -/
theorem candidate (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hr : q < 2*p^2) :
    (1 ≤ k ∧ k < q ∧ (1+(k:ℤ)*q) ∣ P p q) ↔
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ (q-1)/(2*p) ∧ k = 2*p*m ∧
      (1+(k:ℤ)*q) ∣ P p (-(k:ℤ)) := by
  have hm : 0 < 2*p := by omega
  have e : 1-(q:ℤ)*(-(k:ℤ)) = 1+(k:ℤ)*q := by ring
  have e' : 1-(-(k:ℤ))*q = 1+(k:ℤ)*q := by ring
  constructor
  · rintro ⟨hk,hlt,hd⟩
    obtain ⟨m,em⟩ := (residue p q k hp hp7 hq' hq hk hd hr hlt).1
    have mp : 0 < m := Nat.pos_of_mul_pos_left (em ▸ hk : 0 < 2*p*m)
    refine ⟨m,mp,(Nat.le_div_iff_mul_le hm).mpr ?_,em,?_⟩
    · rw [mul_comm, ← em]
      omega
    · rw [← e] at hd ⊢
      exact reciprocalDiv p hp.pos _ _ hd
  · rintro ⟨m,h1,h2,em,hd⟩
    have le := (Nat.le_div_iff_mul_le hm).mp h2
    rw [mul_comm, ← em] at le
    refine ⟨by rw [em]; exact Nat.mul_pos hm h1,by omega,?_⟩
    rw [← e'] at hd ⊢
    exact reciprocalDiv p hp.pos _ _ hd

/-- Every stopped path in the small prime interval has depth one. -/
theorem smallDepth (p q k n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hk : 1 ≤ k) (hd : (1+(k:ℤ)*q) ∣ P p q) (hr : q < 2*p^2)
    (y : ℕ → ℤ) (h : Path p n y) (hyq : y n = (q:ℤ)) (hyk : y (n-1) = -(k:ℤ)) :
    n = 2 := by
  have hn := h.len
  by_contra hne
  have hmin := minK p q k hp hq hq' hk hd
  have hu : (y (n-2+1)).natAbs = k := by
    rw [show n-2+1=n-1 by omega,hyk]
    simp
  have ha := (localStep h hp hp7 (i := n-2) (by omega) (by omega) (by rw [hu]; omega)).1
  rw [hu,Nat.sub_add_cancel hn,hyq,Int.natAbs_natCast] at ha
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp7
  have hr' : (q:ℝ) < 2*(p:ℝ)^2 := by exact_mod_cast hr
  have hk' : (p:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hmin
  have lb : 6 * ((p:ℝ)-4) * ((p:ℝ)-1) ≤ 6*lam p*k :=
    mul_le_mul (by linarith [(lamFacts hp7).2.1]) (by linarith) (by linarith)
      (by linarith [(lamFacts hp7).1])
  nlinarith [sq_nonneg ((p:ℝ)-7)]

end FT
