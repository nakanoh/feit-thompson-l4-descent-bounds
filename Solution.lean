module
public import Ft.Main

/-! Proofs of the public statements. -/
public section
open FT
namespace FeitThompsonL4

/-- A. The exponential improvement for all prime arguments. -/
theorem theoremA
    (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hk : 1 ≤ k) (hd : (1+(k:ℤ)*q) ∣ P p q) :
    1 + (q:ℝ) ^ (1+1/lam p) * Real.exp (1/(8*Real.log q)) < 1+(k:ℝ)*q := by
  apply expGap hq'.one_lt hk
  rcases lt_or_ge k q with hlt | hge
  · obtain ⟨n,y,h,a,b⟩ := descend p q k hp hp7 hq hk hlt hd
    rcases classify p q k n hp hp7 hq hk y h a b with ⟨_,_,N,u,v,d,_⟩ | ⟨_,g⟩
    · rcases (Nat.dvd_prime hq').mp d with e | e <;> omega
    · exact g
  · exact trivialGap hp7 hq hge

/-- B. Both strict bounds below twice the square. -/
theorem theoremB
    (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hk : 1 ≤ k) (hd : (1+(k:ℤ)*q) ∣ P p q)
    (hr : q < 2*p^2) :
    q < k^(p-4) ∧ 1+(q:ℝ)^(1+1/((p:ℝ)-4)) < 1+(k:ℝ)*q := by
  obtain ⟨x,z⟩ := smallRegion p q k hp hp7 hq' hq hk hd hr
  exact ⟨x,z⟩

/-- Section 3. The reflected central difference for n at least three. -/
theorem centralDivisor
    (p q k n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq : p < q)
    (hk : 1 ≤ k) (y : ℕ → ℤ) (h : Path p n y) (hyq : y n = (q:ℤ))
    (hyk : y (n-1) = -(k:ℤ)) (hz : y 0 = 0) (hn : 3 ≤ n) :
    1 < (center y n).natAbs ∧ (center y n).natAbs < q ∧ (center y n).natAbs ∣ q := by
  rcases classify p q k n hp hp7 hq hk y h hyq hyk with ⟨_,_,N,u,v,d,e⟩ | ⟨hnz,_⟩
  · simpa only [e hn] using (show 1 < N ∧ N < q ∧ N ∣ q from ⟨u,v,d⟩)
  · exact (hnz hz).elim

/-- C. Existence, classification of every stopped path and the excluded gap interval. -/
theorem theoremC
    (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hq : p < q) (hk : 1 ≤ k) (hlt : k < q) (hd : (1+(k:ℤ)*q) ∣ P p q) :
    (∃ (n : ℕ) (y : ℕ → ℤ), Path p n y ∧ y n = (q:ℤ) ∧ y (n-1) = -(k:ℤ)) ∧
    (∀ (n : ℕ) (y : ℕ → ℤ), Path p n y → y n = (q:ℤ) → y (n-1) = -(k:ℤ) →
      (y 0 = 0 ∧ gap p q k < 0 ∧
        ∃ N : ℕ, 1 < N ∧ N < q ∧ N ∣ q ∧ (3 ≤ n → N = (center y n).natAbs)) ∨
      (y 0 ≠ 0 ∧ 1/8 < gap p q k)) ∧
    ¬ (0 ≤ gap p q k ∧ gap p q k ≤ 1/8) := by
  obtain ⟨n,y,h,u,v⟩ := descend p q k hp hp7 hq hk hlt hd
  refine ⟨⟨n,y,h,u,v⟩,?_,?_⟩
  · intro m z path a b
    exact classify p q k m hp hp7 hq hk z path a b
  · rintro ⟨lo,hi⟩
    by_cases hz : y 0 = 0
    · have e := zeroGap p n hp hp7 y h hz
      exact lo.not_gt (by simpa [u,v] using e)
    · have e := positiveGap h hp hp7 hz
      exact hi.not_gt (by simpa [u,v] using e)

end FeitThompsonL4
