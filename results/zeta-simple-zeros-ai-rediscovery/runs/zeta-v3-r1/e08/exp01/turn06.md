REPORT:

**\(\kappa=0\) is the strongest unconditional density bound established here.** With the definitions unchanged, the verified Lean proof is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

It uses only `propext`, `Classical.choice`, and `Quot.sound`. For every \(\varepsilon>0\), the left side is nonpositive and the right side is nonnegative, at **every** height \(T\).

**The contraction argument compiled; its numerical hypotheses were verified outside Lean.** Turn 3 compiled `FirstZeroDisk.simple_zero_of_bounds`, with the following interface:

```lean
open FirstZeroDisk in
example
    (hval : ‖riemannZeta center‖ < 1 / 25000)
    (hder : ∀ z ∈ disk, ‖deriv riemannZeta z - 4 / 5‖ ≤ 2 / 5)
    (hreflect : ∀ z ∈ disk, riemannZeta z = 0 →
      riemannZeta (1 - (starRingEnd ℂ) z) = 0) :
    ∃ ρ ∈ disk, IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
      analyticOrderAt riemannZeta ρ = 1 :=
  simple_zero_of_bounds hval hder hreflect
```

Here \(c=1/2+14.134725i\) and \(D=\overline B(c,10^{-4})\). For \(F(z)=z-\tfrac54\zeta(z)\), the derivative hypothesis gives \(|F'|\le 1/2\) on the convex disk, and the value hypothesis gives \(|F(c)-c|<10^{-4}/2\). Thus \(F\) maps \(D\) into itself with Lipschitz constant at most \(1/2\). At a minimizer \(x\) of \(|F(x)-x|\) on \(D\),
\[
|F(x)-x|\le |F(F(x))-F(x)|\le \tfrac12|F(x)-x|.
\]
Hence \(x\) is a fixed point, and contraction makes it unique. Fixed points are exactly zeros. Reflection preserves the disk, so the reflected zero must equal \(x\), giving \(\Re x=1/2\). Finally \(|\zeta'(x)|\ge 4/5-2/5>0\), giving analytic order one.

**Exact numerical certificate.** Let \((s)_k=s(s+1)\cdots(s+k-1)\). The finite Euler–Maclaurin expression tested was
\[
A(s)=\sum_{n=1}^{31}n^{-s}+32^{-s}
\left(\frac{32}{s-1}+\frac12+\frac{s}{12\cdot32}
-\frac{(s)_3}{720\cdot32^3}+\frac{(s)_5}{30240\cdot32^5}\right).
\]
Turn 4 used outward-rounded integer intervals on a \(2^{-80}\) grid. Its enclosures were
\[
\begin{aligned}
A(c)&\in10^{-8}\bigl([1,2]+i[-12,-11]\bigr),\\
A'(z)-4/5&\in10^{-3}\bigl([-52,19]+i[89,160]\bigr)
\qquad(z\in D).
\end{aligned}
\]
The second enclosure is uniform, not a sample at the center: the computation used \(\log n<4\) and
\[
|n^{-z}-n^{-c}|\le e^{10^{-4}\log n}-1\le 1/2499
\]
before evaluating the derivative by the product rule.

On \(\overline B(c,1/8)\), all six factors in \((s)_6\) have modulus below \(16\), and \(\Re s>0\). The Euler–Maclaurin integral remainder \(E=\zeta-A\), using \(\sup_x|B_6(\{x\})|\le 1/42\), therefore satisfies
\[
|E(s)|\le \frac{16^6}{42\cdot6!}\int_{32}^{\infty}x^{-6}\,dx
=\frac1{302400}.
\]
Every radius-\(1/9\) circle centered in \(D\) lies in the larger disk. Cauchy's estimate gives \(|E'(z)|\le 9/302400\) on \(D\). Adding the coordinate bounds proves both requested inequalities:
\[
|\zeta(c)|\le 14\cdot10^{-8}+1/302400<1/25000,\qquad
|\zeta'(z)-4/5|\le 212/1000+9/302400<2/5.
\]

**What remains unverified in Lean:** turn 5 failed because `fun hw => hs _ hw` bound the sphere point, not its membership proof. The proposed replacement `by intro w hw; exact hs w hw` was not rerun. The Euler–Maclaurin identity and remainder bound for Mathlib's `riemannZeta`, the interval calculation, and the reflection hypothesis were not discharged in Lean. Thus the local result is a compiled **conditional** theorem and a separate numerical certificate, not an unconditional Lean witness. The line is promising for certifying one simple zero; even a complete replay on this disk would give no positive asymptotic density bound.
