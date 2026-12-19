**I know of no counterexample.** The most useful classical construction here is complex multiplication: it gives explicit nonresidues killed at the terminal rank and explains the \(p=13,\ c=2\) zero. Conversely, the backward-sieve example \(p=23\) has an explicit survivor. Neither result settles the conjecture.

1. **Small-prime search: use Legendre’s generating function as an independent check.** For \(m=(p-1)/2\) and \(0\le r<p\),
   \[
   [z^r](1-2cz+cz^2)^m=c^{\lceil r/2\rceil}Q_r(c)\pmod p.
   \]
   Indeed, the classical generating function has exponent \(-1/2\); through degree \(p-1\) its binomial coefficients agree modulo \(p\) with those for exponent \(m\). Substituting \(x=\sqrt c\) and scaling \(z\) by \(\sqrt c\) gives the formula. Thus a nonresidue survives exactly when the coefficients through degree \(m\) are all nonzero. This checks the factorial recurrence without reusing its parity update.

2. **Terminal rank: use Deuring’s supersingular reduction theorem.** For \(p>3\), put \(t=(1-\sqrt c)/2\). The Legendre curve with parameter \(t\) has
   \[
   j=256\frac{(1-t+t^2)^3}{t^2(1-t)^2}
     =64\frac{(c+3)^3}{(1-c)^2}.
   \]
   Its Hasse invariant vanishes exactly when \(Q_m(c)=0\), for nonresidue \(c\). Two classical CM values therefore give exact test families: \(c=-3\) gives \(j=0\) and is killed whenever \(\left(\frac{-3}{p}\right)=-1\); \(c=-63\) gives \(j=-3375\), of CM discriminant \(-7\), and is killed whenever \(p>7\) and \(\left(\frac{-7}{p}\right)=-1\). In the second family, \(-63=9(-7)\) guarantees that the seed itself is a nonresidue. At \(p=13\) it reduces to \(2\). For the proposed prime bands, every terminal root maps to an **\(\mathbb F_p\)-rational** supersingular \(j\), with at most three \(c\)'s per \(j\); counting all supersingular \(j\)'s over \(\mathbb F_{p^2}\) would test the wrong locus.

3. **Backward search: use a squarefree product sieve.** Take \(M\) to be the product of the eligible primes. Accumulate each \(N_a\) modulo \(M\); then \(\gcd(M,N_{-1}\bmod M,N_{-4}\bmod M)\) retains exactly the primes killing both seeds, without factoring either integer product. As a check on what retention means, at \(p=23\) the nonresidue \(c=5\) gives, by the stated recurrence,
   \[
   (r!Q_r(5))_{r=0}^{11}\equiv(1,1,14,20,22,16,8,11,19,10,9,17)\pmod{23}.
   \]
   Every entry is nonzero, so \(23\) satisfies the conjecture despite killing both seeds.

These are memory-based constructions and exact spot checks, not results of the proposed range searches.
