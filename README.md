# Effective rational S-unit equations

For a finite set of primes $S$, a rational $S$-unit is a nonzero fraction whose
reduced numerator and denominator have no prime divisor outside $S$. Signs are
unrestricted. Write $h(x/y)=\log\max(|x|,y)$ for coprime integers $x,y$ with
$y>0$. All logarithms are natural.

[The public theorem](SUnitChallenge.lean) `EffectiveSUnit.effective_s_unit_equation`
says that if $u,v$ are rational $S$-units with $u+v=1$ and $0<\varepsilon\le 1$, then

$$
(1-\varepsilon)\max\{h(u),h(v)\}
< \sum_{p\in S}\log p
  +3(1+\log 2)\,R\!\left(3,\left\lceil 1/\varepsilon\right\rceil\right).
$$

Here $R(d,m)$ is `granvilleCutoff d m`. Its entire formula, including the
natural-number ceilings, appears in the challenge. For fixed $\varepsilon<1$
the only dependence on $S$ is through the log of the product of its primes.
For example, at $\varepsilon=1/2$ each numerator in absolute value and each
positive denominator is strictly less than

$$
\left(\prod_{p\in S} p\right)^2 \exp\bigl(6(1+\log 2) R(3,2)\bigr).
$$

This finite search bound is a mathematical consequence of the inequality.
The multiplier is enormous and uses noncomputable real operations in Lean.
The endpoint $\varepsilon=1$ gives a strict inequality with zero left side
and supplies no height bound.

## Why both heights have the same constant

Write $u=x/y$ in lowest terms. Since $v=1-u$, its reduced denominator is
also $y$ and its signed numerator is $y-x$. In particular $x$, $y$ and
$y-x$ are all nonzero. Every prime divisor of their product belongs to $S$.

The [proof](SUnitSolution.lean) takes the monic polynomial $f=X^2-X$ with
distinct rational roots $0,1$. Declaring degree three gives the homogeneous
form $F=XY(X-Y)$, with a simple factor $Y$ at infinity. Its coefficient norm
is two. The [additive Granville inequality](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Charts.lean)
applied with [the strong theorem](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Main.lean)
bounds $(1-\varepsilon)h(u)$ by the displayed right side with the prime sum
replaced by $\log\operatorname{rad}|F(x,y)|$. This log counts each prime
once and is at most the sum over $S$.

The heights may differ. For instance $u=-1$, $v=2$ have heights $0$ and
$\log 2$. Swapping $u$ and $v$ gives a second bound with the same right
side. Since $1-\varepsilon\ge 0$, taking the maximum preserves the strict
inequality without increasing the additive term.

## Checking the proof

Use Lean 4.35.0 with the [pinned Lake dependencies](lake-manifest.json).
From the repository root run

```sh
lake --wfail build
lake build SUnitChallenge
lake --wfail build SUnitCompare
```

The default targets are the proof and [axiom audit](SUnitAudit.lean).
The audit kernel-checks local proofs and traverses the public theorem's
dependencies, including private bodies. It requires exactly `propext`,
`Classical.choice` and `Quot.sound`. The Mathlib-only challenge deliberately
contains one `sorry`, so its separate build emits a warning. Build it before
running [the comparison](SUnitCompare.lean), which reads its declarations as
data and checks definitional equality in the solution environment. Neither
the proof nor the audit imports the challenge. [Comparator](comparator.json)
selects the single public theorem.

## Provenance

This companion specializes the whole-value inequality proved in
[GranvilleRidout](https://github.com/saasom/effective-granville-ridout-roth/tree/c9639a711c8d4546fa6b61c793086f47a74edbe7).
The comparison code follows that project's kernel checks. Its dependencies
include OpenAI's Lean work on the probe obstruction and auxiliary polynomials,
corresponding to [V] and [W] in [the bibliography](formalization.yaml).
OpenAI's [W] also gives an effective abc theorem. The claim here concerns the
specific rational two-variable inequality and constant above. No claim of
historical priority or optimality is made.

Sigurd Høystad · [Apache-2.0](LICENSE)
