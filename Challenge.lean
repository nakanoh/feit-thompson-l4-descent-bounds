module
public import Ft.Link
public import Ft.Powers
public import Ft.Sharp
public import Ft.Common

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

/-- C. Depth-specific upper and lower bounds at a nonzero stop. -/
theorem positiveDepth
    (p n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (y : ℕ → ℤ)
    (h : Path p n y) (hne : y 0 ≠ 0) :
    ((y n).natAbs:ℝ) < ((y (n-1)).natAbs:ℝ) ^ depthExponent p (n-1) ∧
    ((p:ℝ)-1)^(((p:ℝ)-9/2)^(n-2)) ≤ ((y n).natAbs:ℝ) :=
  FT.depthPowers h hp hp7 hne

/-- D. Positive stops with bounded gap at arbitrarily large integer arguments. -/
theorem theoremD
    (N : ℕ) :
    ∃ q k n : ℕ, N < q ∧ 7 < q ∧ 1 ≤ k ∧ k < q ∧
      (1+(k:ℤ)*q) ∣ P 7 q ∧ Path 7 n Sharp.branch ∧ Sharp.branch 0 = 28 ∧
      Sharp.branch n = q ∧ Sharp.branch (n-1) = -(k:ℤ) ∧
      1/8 < gap 7 q k ∧ gap 7 q k < 6 :=
  FT.sharpWitness N

/-- D. No fixed positive addition to the exponent works for all positive stops. -/
theorem sharpExponent
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ q k n : ℕ, N < q ∧ 7 < q ∧ 1 ≤ k ∧ k < q ∧
      (1+(k:ℤ)*q) ∣ P 7 q ∧ Path 7 n Sharp.branch ∧ Sharp.branch 0 = 28 ∧
      Sharp.branch n = q ∧ Sharp.branch (n-1) = -(k:ℤ) ∧
      (k:ℝ) < (q:ℝ) ^ (1/lam 7 + ε) :=
  FT.sharpExponent ε hε N

/-- Section 6. Exact test for the small prime interval. -/
theorem smallCandidates
    (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hr : q < 2*p^2) :
    (1 ≤ k ∧ k < q ∧ (1+(k:ℤ)*q) ∣ P p q) ↔
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ (q-1)/(2*p) ∧ k = 2*p*m ∧
      (1+(k:ℤ)*q) ∣ P p (-(k:ℤ)) :=
  FT.candidate p q k hp hp7 hq' hq hr

/-- Section 6. Depth one throughout the small prime interval. -/
theorem smallDepth
    (p q k n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hk : 1 ≤ k) (hd : (1+(k:ℤ)*q) ∣ P p q) (hr : q < 2*p^2)
    (y : ℕ → ℤ) (h : Path p n y) (hyq : y n = (q:ℤ)) (hyk : y (n-1) = -(k:ℤ)) :
    n = 2 :=
  FT.smallDepth p q k n hp hp7 hq' hq hk hd hr y h hyq hyk

/-- Section 6. Bounds and congruence for a common prime factor. -/
theorem commonPrime
    (p q ℓ : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hℓ : ℓ.Prime) (hd : (ℓ:ℤ) ∣ P p q) (hd' : (ℓ:ℤ) ∣ P q p) :
    2*p*q ∣ ℓ-1 ∧
    1+(q:ℝ)^(1+1/lam p) * Real.exp (1/(8*Real.log q)) < (ℓ:ℝ) ∧
    (q < 2*p^2 → q < ((ℓ-1)/q)^(p-4) ∧ 1+(q:ℝ)^(1+1/((p:ℝ)-4)) < (ℓ:ℝ)) :=
  FT.commonPrime p q ℓ hp hp7 hq' hq hℓ hd hd'

end FeitThompsonL4
