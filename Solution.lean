module
public import Ft.Link
public import Ft.Powers
public import Ft.Sharp
public import Ft.Common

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

/-- C. Depth-specific upper and lower bounds at a nonzero stop. -/
theorem positiveDepth
    (p n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (y : ℕ → ℤ)
    (h : Path p n y) (hne : y 0 ≠ 0) :
    ((y n).natAbs:ℝ) < ((y (n-1)).natAbs:ℝ) ^ depthExponent p (n-1) ∧
    ((p:ℝ)-1)^(((p:ℝ)-9/2)^(n-2)) ≤ ((y n).natAbs:ℝ) := by
  exact ⟨(depthPowers h hp hp7 hne).1,depthGrowth h hp hp7 hne⟩

/-- D. Positive stops with bounded gap at arbitrarily large integer arguments. -/
theorem theoremD
    (N : ℕ) :
    ∃ q k n : ℕ, N < q ∧ 7 < q ∧ 1 ≤ k ∧ k < q ∧
      (1+(k:ℤ)*q) ∣ P 7 q ∧ Path 7 n Sharp.branch ∧ Sharp.branch 0 = 28 ∧
      Sharp.branch n = q ∧ Sharp.branch (n-1) = -(k:ℤ) ∧
      1/8 < gap 7 q k ∧ gap 7 q k < 6 := by
  obtain ⟨q,k,n,u,v,w,t,d,h,a,b,c,lo,hi⟩ := sharpWitness N
  exact ⟨q,k,n,u,v,w,t,d,h,a,b,c,lo,hi⟩

/-- D. No fixed positive addition to the exponent works for all positive stops. -/
theorem sharpExponent
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ q k n : ℕ, N < q ∧ 7 < q ∧ 1 ≤ k ∧ k < q ∧
      (1+(k:ℤ)*q) ∣ P 7 q ∧ Path 7 n Sharp.branch ∧ Sharp.branch 0 = 28 ∧
      Sharp.branch n = q ∧ Sharp.branch (n-1) = -(k:ℤ) ∧
      (k:ℝ) < (q:ℝ) ^ (1/lam 7 + ε) := by
  exact FT.sharpExponent ε hε N

/-- Section 6. Exact test for the small prime interval. -/
theorem smallCandidates
    (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hr : q < 2*p^2) :
    (1 ≤ k ∧ k < q ∧ (1+(k:ℤ)*q) ∣ P p q) ↔
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ (q-1)/(2*p) ∧ k = 2*p*m ∧
      (1+(k:ℤ)*q) ∣ P p (-(k:ℤ)) := by
  have hiff := candidate p q k hp hp7 hq' hq hr
  exact ⟨hiff.mp,hiff.mpr⟩

/-- Section 6. Depth one throughout the small prime interval. -/
theorem smallDepth
    (p q k n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hk : 1 ≤ k) (hd : (1+(k:ℤ)*q) ∣ P p q) (hr : q < 2*p^2)
    (y : ℕ → ℤ) (h : Path p n y) (hyq : y n = (q:ℤ)) (hyk : y (n-1) = -(k:ℤ)) :
    n = 2 := by
  exact FT.smallDepth p q k n hp hp7 hq' hq hk hd hr y h hyq hyk

/-- Section 6. Bounds and congruence for a common prime factor. -/
theorem commonPrime
    (p q ℓ : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hℓ : ℓ.Prime) (hd : (ℓ:ℤ) ∣ P p q) (hd' : (ℓ:ℤ) ∣ P q p) :
    2*p*q ∣ ℓ-1 ∧
    1+(q:ℝ)^(1+1/lam p) * Real.exp (1/(8*Real.log q)) < (ℓ:ℝ) ∧
    (q < 2*p^2 → q < ((ℓ-1)/q)^(p-4) ∧ 1+(q:ℝ)^(1+1/((p:ℝ)-4)) < (ℓ:ℝ)) := by
  obtain ⟨d,a,b⟩ := FT.commonPrime p q ℓ hp hp7 hq' hq hℓ hd hd'
  exact ⟨d,a,b⟩

end FeitThompsonL4
