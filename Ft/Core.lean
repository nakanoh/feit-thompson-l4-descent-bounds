module
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
@[expose] public section
namespace FT
def P (p : ℕ) (z : ℤ) : ℤ := ∑ i ∈ Finset.range p, z ^ i
noncomputable def lam (p : ℕ) : ℝ := ((p : ℝ) - 3 + Real.sqrt (((p : ℝ) - 3)^2 - 4)) / 2

def center (y : ℕ → ℤ) (n : ℕ) : ℤ := y (n/2+1) - y ((n-1)/2)

structure Path (p n : ℕ) (y : ℕ → ℤ) : Prop where
  len : 2 ≤ n
  stop : y 0 = 0 ∨ (y 1).natAbs ≤ (y 0).natAbs
  nz : ∀ i, 1 ≤ i → i ≤ n → y i ≠ 0
  inc : ∀ i, 1 ≤ i → i < n → (y i).natAbs < (y (i+1)).natAbs
  alt : ∀ i, i < n → y i * y (i+1) ≤ 0
  eqn : ∀ i, i+2 ≤ n → (1-y i*y (i+1))*(1-y (i+1)*y (i+2)) = P p (y (i+1))

noncomputable def gap (p q k : ℕ) : ℝ :=
  (Real.log k - Real.log q / lam p) * Real.log q

end FT
