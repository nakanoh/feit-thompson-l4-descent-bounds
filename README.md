# Explicit divisor bounds from signed descent

[![Verify](https://github.com/nakanoh/feit-thompson-l4-descent-bounds/actions/workflows/verify.yml/badge.svg)](https://github.com/nakanoh/feit-thompson-l4-descent-bounds/actions/workflows/verify.yml)

This repository formalizes partial results related to the
[Feit–Thompson prime conjecture](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/FeitThompsonPrimeConjecture.lean).
The upstream statement asks whether the entire first geometric sum can
divide the second. That question remains outside this development.

## Statements

Let $p$ be prime, $7 \le p < q$, and $d=1+kq$ with $k\ge 1$.
Assume $d \mid P_p(q)$ where $P_p(z)=\sum_{i=0}^{p-1} z^i$.
Write $h=p-3$, $\lambda=(h+\sqrt{h^2-4})/2$ and
$G=(\log k - (\log q)/\lambda)\log q$.
All logarithms are natural. The parameters are natural numbers, the
polynomial and its divisibility are over the integers, and the estimates
are over the reals.

* **A** (`FeitThompsonL4.theoremA`). For prime $q$,
  $d>1+q^{1+1/\lambda}\exp(1/(8\log q))$. This includes the interval below $p^2$.
* **B** (`FeitThompsonL4.theoremB`). For prime $q<2p^2$, both
  $q<k^{p-4}$ and $d>1+q^{1+1/(p-4)}$ hold.
* **C** (`FeitThompsonL4.theoremC`). Allow any integer $q>p$ and assume $k<q$.
  A stopped signed path exists. Every such path has either a zero terminal
  entry with $G<0$ and an explicit proper divisor of $q$, or a nonzero
  terminal entry with $G>1/8$. In particular $0\le G\le 1/8$ is impossible.
* **Central divisor** (`FeitThompsonL4.centralDivisor`). When $y_0=0$ and
  $n\ge3$, the divisor is $|y_{\lfloor n/2\rfloor+1}-y_{\lfloor(n-1)/2\rfloor}|$.
  At $n=2$, the proof in `Ft.Descent` uses a direct factorization.
* **Depth refinement** (`positiveDepth`). At a nonzero stop,
  $(p-1)^{(p-9/2)^{s-1}}\le q < k^{r_s}$, where $r_1=p-4$ and
  $r_{j+1}=p-3-1/r_j$. The order and range of these exponents are
  proved in `FT.depthIncreasing` and `FT.depthExponent_bounds`.
* **D** (`theoremD`, `sharpExponent`). For $p=7$ the sequence starting
  at $28,-4,7$ gives arbitrarily large integer arguments with a nonzero
  stop and $1/8<G<6$. Any fixed positive increase in the exponent fails
  somewhere arbitrarily far along this sequence. This leaves both the
  prime-argument optimum and the best constant open.
* **Small interval** (`smallCandidates`, `smallDepth`). With both primes and
  $q<2p^2$, the candidates $1\le k<q$ are exactly the multiples $2pm$
  within range satisfying the reciprocal divisibility test. Their paths
  have $n=2$, hence depth one.
* **Common factors** (`commonPrime`). If a prime $\ell$ divides both sums,
  then $2pq\mid\ell-1$ and the bounds in A and B apply to $\ell$ in
  their respective ranges.

These short names use the namespace `FeitThompsonL4`.
`FT.quotient` identifies $P_p(q)$ with the integer cast of the natural
quotient in the upstream definition. `FT.zeroPower` gives $k^\lambda<q$
from the negative gap.

## Reading the proof

`Ft.Core` defines the geometric sum, the two real quantities and `FT.Path`.
Indexing runs backwards from the stop to $y_n=q$ and $y_{n-1}=-k$,
with $n=s+1$ for a descent of depth $s$. The terminal magnitude is
$|y_0|$. Starting with index one the magnitudes strictly increase.
The relation at three adjacent entries $v,y,t$ is
$(1-vy)(1-yt)=P_p(y)$. The signs alternate, so the stopping rule is
exactly zero or a magnitude at least as large as the preceding magnitude
in the forward descent.

`Ft.Descent` constructs a path by descent on natural magnitudes.
`Ft.Reflect` and `Ft.Central` transport congruences across the middle
even at a noninvertible factor. `Ft.Zero` controls the sign in that branch.
For the other branch `Ft.Initial` starts a strengthened product inequality
and `Ft.Propagate` preserves it along the path. `Ft.Main` closes both
branches and handles $k\ge q$ separately. `Ft.Translate` converts the
logarithmic gap to A and derives B using $k\ge p-1$ and $2p^2<6^{p-4}$.

The reference and implementation are separate modules with the same named
statements and a shared, fully proved library. They cannot be imported
together. The comparator checks their agreement and proof validity.
The mapping to the supplied note is documented in [formalization.yaml](formalization.yaml).
The development uses Lean and Mathlib with explicit constants throughout.

## Reproduce

Use the toolchain in `lean-toolchain` and the pinned Lake manifest. The
[workflow](.github/workflows/verify.yml) provides the Ubuntu 24.04
Bubblewrap AppArmor setup. Run the commands in a clean checkout with
Python 3, PyYAML and Bubblewrap installed.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 scripts/verify.py
lake exe cache get
lake --wfail build Ft Challenge Solution
lake env bash scripts/replay.sh
python3 scripts/targets.py | lake env lean --stdin
ulimit -s 262144
lake comparator
```

## License

Apache-2.0. Copyright 2026 Hirofumi Nakano.
