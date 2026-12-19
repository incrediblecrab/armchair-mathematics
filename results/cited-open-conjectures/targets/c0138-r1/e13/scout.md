I don’t know of a pre-2026 counterexample with \(M^2>P^3\), where \(M=\min(p^s,kq^s)\). The strongest lead is for the **\(p=q+1\) hypothesis**: classical continued-fraction criteria reduce the whole window to a search using just five fixed real numbers. The reductions below are deductions from older methods, not published counterexamples or completed scans.

1. **High-degree resonance: use continued fractions of \(\tfrac12\log k\).** Put \(h=2q+1\) and \(L=\log(1+1/q)\). The classical series \(L=2\operatorname{arctanh}(1/h)\) gives
   \[
   0<\frac{hL}{2}-1\le \frac{1}{3(h^2-1)}.
   \]
   Consequently, the proposed necessary condition \(|sL-\log k|<q^{-6}\) implies
   \[
   \left|\frac{s}{h}-\frac{\log k}{2}\right|
   <\frac{\log k}{6(h^2-1)}+\frac{q^{-6}}2.
   \]
   For \(q\ge10^4\), the right side is below \(1/(2h^2)\) for \(k=6,10,14,15\), and below \(1/h^2\) for \(k=21\). Thus **Legendre’s criterion** forces the reduced \(s/h\) to be a convergent in the first four cases; in the last case the classical \(1/b^2\) criterion allows only convergents and intermediate convergents. Enumerate these through denominator \(500001\). Crucially, for each reduced \(a/b\), test **multiples** \((s,h)=(ma,mb)\) with odd \(20001\le h\le500001\); assuming \(\gcd(s,h)=1\) could miss a witness. This is a more direct finite test than applying Laurent–Mignotte–Nesterenko’s bounds for two logarithms.

2. **Prime-power denominators: Ridout explains sparsity, not a cutoff.** Ridout’s \(p\)-adic extension of Roth’s theorem implies that, for fixed irrational algebraic \(\alpha=\ell^{r/s}\), only finitely many reduced \(p/\ell^t\) satisfy \(|\alpha-p/\ell^t|<\ell^{-2t}\). This applies already to the proposed digit-run filter, but gives no usable largest \(t\); it does not certify the \(8192\) window. There is an **exact exclusion** before scanning: if \(g=\gcd(r,s)\ge3\), write \(p^s=A^g,\ kq^s=B^g\), and \(w=\min(A,B)\). Then \(M=w^g\) and \(D=|A^g-B^g|\ge g w^{g-1}\), so \(P^3\ge D^3>M^2\). This removes \(s=9,\ r=3,6\) for **every** \(t\), with no restriction on the defect.

3. **Padé cancellation: separate coefficient divisibility from specialization.** Baker’s work on rational approximations to \(\sqrt[3]{2}\), and later work of Chudnovsky and Voutier on binomial hypergeometric approximants, are relevant precedents for controlling denominators after cancellation. A concrete first-order check: with \(A=u^s,\ B=kv^s\), the \([1/1]\) approximation gives the raw pair
   \[
   U=u\big((s-1)A+(s+1)B\big),\qquad
   V=v\big((s+1)A+(s-1)B\big).
   \]
   After dividing \(A,B\) by their gcd, the gcd of the two bracketed forms divides **\(4s\)**, their determinant in absolute value. At higher order, the analogous tool is the **homogeneous resultant**: at coprime arguments, the gcd of two integral Padé forms divides their nonzero resultant. Track the outer \(u,v\) factors separately, and impose \(\gcd(p,k)=1\) **after** reduction, not on the seed. The resultant identifies possible cancellation primes; only the reduced pair’s actual defect decides \(M^2>P^3\).
