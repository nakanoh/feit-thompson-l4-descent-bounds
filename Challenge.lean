module
public import Ft.Main

/-! Reference statements with checked proofs. -/
public section
open FT
namespace FeitThompsonL4

/-- A. The exponential improvement for all prime arguments. -/
theorem theoremA
    (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hk : 1 ≤ k) (hd : (1+(k:ℤ)*q) ∣ P p q) :
    1 + (q:ℝ) ^ (1+1/lam p) * Real.exp (1/(8*Real.log q)) < 1+(k:ℝ)*q :=
  FT.expGap hq'.one_lt hk (FT.primeGap p q k hp hp7 hq' hq hk hd)

/-- B. Both strict bounds below twice the square. -/
theorem theoremB
    (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hk : 1 ≤ k) (hd : (1+(k:ℤ)*q) ∣ P p q)
    (hr : q < 2*p^2) :
    q < k^(p-4) ∧ 1+(q:ℝ)^(1+1/((p:ℝ)-4)) < 1+(k:ℝ)*q :=
  FT.smallRegion p q k hp hp7 hq' hq hk hd hr

/-- Section 3. The reflected central difference for n at least three. -/
theorem centralDivisor
    (p q k n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq : p < q)
    (hk : 1 ≤ k) (y : ℕ → ℤ) (h : Path p n y) (hyq : y n = (q:ℤ))
    (hyk : y (n-1) = -(k:ℤ)) (hz : y 0 = 0) (hn : 3 ≤ n) :
    1 < (center y n).natAbs ∧ (center y n).natAbs < q ∧ (center y n).natAbs ∣ q := by
  obtain ⟨N,u,v,d,e⟩ := properCenter p q k n hp hp7 hq hk y h hyq hyk hz
  rw [← e hn]
  exact ⟨u,v,d⟩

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
  have ex := descend p q k hp hp7 hq hk hlt hd
  refine ⟨ex,fun n => classify p q k n hp hp7 hq hk,?_⟩
  obtain ⟨n,y,h,u,v⟩ := ex
  rintro ⟨a,b⟩
  rcases classify p q k n hp hp7 hq hk y h u v with ⟨_,g,_⟩ | ⟨_,g⟩
  · exact (not_lt_of_ge a) g
  · exact (not_lt_of_ge b) g

end FeitThompsonL4
