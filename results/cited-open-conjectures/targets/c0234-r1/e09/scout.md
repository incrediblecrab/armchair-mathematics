I know of **no pre-paper counterexample** at any of the three parameters. The strongest independent check I get from classical methods is for \((22,8)\): **exactly 50,714 moduli pass the trace test, giving 186,466 solution classes before shear factorization**. These counts are deductions from the proposed congruence, not published girth results. They isolate what would still have to fail for this parameter to be a counterexample.

**1. \((22,8)\): Artin–Schreier theory and polynomial continued fractions.** Factor \(a\) over \(\mathbb F_8\). For each distinct irreducible factor \(P\) of degree \(d\), with root \(u\), the local test is
\[
\operatorname{Tr}_{\mathbb F_{8^d}/\mathbb F_2}(u^{-13})=0.
\]
If it passes, the two roots of \(y^2+y=u^{-13}\) each lift uniquely modulo every power of \(P\), since the derivative is \(1\). Thus a passing modulus has \(2^{\omega(a)}\) solutions, where \(\omega\) counts **distinct** factors. These are standard finite-field methods as in Lidl–Niederreiter, *Finite Fields*.

For an exact audit, the numbers \(N_d\) of passing irreducibles of degrees \(1,\ldots,6\), excluding \(P=s\), are
\[
(3,12,84,592,3276,21756).
\]
Except in degree four, \(u\mapsto u^{-13}\) permutes the nonzero elements, so one counts trace-zero elements and removes proper subfields using the ambient trace. In degree four, decompose \(\mathbb F_{4096}^{*}\) into subgroups of orders \(63\) and \(65\). Of the 65 norm-one elements, 13 have thirteenth power \(1\), giving all 63 base-field scalars trace zero; each of the other 52 gives 31. Removing the 63 nonzero proper-subfield elements gives \(N_4=(13\cdot63+52\cdot31-63)/4=592\). The two audit counts are therefore
\[
[T^6]\prod_{d=1}^6(1-T^d)^{-N_d}=50{,}714,\qquad
[T^6]\prod_{d=1}^6\left(\frac{1+T^d}{1-T^d}\right)^{N_d}=186{,}466.
\]
For the remaining peeling step, Mesirov–Sweet's 1987 work on polynomial continued fractions in characteristic two is relevant prior art. It does **not** establish that a numerator constrained by this trace equation has the required partial quotients.

**2. \((28,5)\) and \((20,11)\): Euler continuants give an independent factor-and-peel search.** For a half of length \(2m\), take \(m=8\) or \(6\), respectively. Under the proposed necessary diagonal identity, write \(s=z^2\) and
\[
A=\begin{pmatrix}d+\alpha s^m&zb\\ze&d\end{pmatrix}.
\]
Then the determinant gives the ordinary polynomial factorization
\[
be=\frac{d(d+\alpha s^m)-1}{s}.
\]
Here \(d(0)=1\) and \(\deg d=\deg b=\deg e=m-1\); the leading terms cannot cancel in a product of nonzero alternating shears. This leaves **250,000** pairs \((d,\alpha)\) over \(\mathbb F_5\), or **1,464,100** over \(\mathbb F_{11}\). For each pair, enumerate degree-\((m-1)\) divisors \(b\), including scalar multiples, and obtain \(e\) by division. Undo the last shear by leading-coefficient cancellation and iterate, accepting only \(2m\) nonzero increments ending at the identity. This cross-checks both proposed searches without relying on either the bit masks or the singular linear-system cases.

**3. \((20,11)\): a root-of-unity matching family gives a positive control, not a descent argument.** On an even cycle of length \(n\), set \(f_i=r^i\) with \(r\) of order \(n\). Rotation gives \(M(t)=M(rt)\); since \(\deg M\le n/2<n\) and \(M(0)=1\), this forces \(M=1\). Thus \(n=12\) gives an explicit positive control for the matching equations over \(\mathbb F_{121}\), using its norm-one subgroup of order 12. It does **not** give one over \(\mathbb F_{11}\): the successive weight ratio is \(r\notin\mathbb F_{11}\), and taking norms need not preserve the matching sums.

Lazebnik–Ustimenko–Woldar's *A new series of dense graphs of high girth* is the classical lower-bound reference. None of the checks above supplies the missing upper-bound witness or an exhaustive exclusion from (1), so I would not report the conjecture false.
