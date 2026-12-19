REPORT:

**No counterexample: the diagonal witness fails for every prime \(p\ge5\) in the proposed family.** The exact rational KdV computation gave:

| \((p,g,d)\) | \(\nu_p(A(g,p))\) | \(p^{p+1}\langle\tau_d^p\rangle_g\bmod p\) |
|---|---:|---:|
| \((7,22,10)\) | \(-6\) | \(0\) |
| \((11,56,16)\) | \(-10\) | \(0\) |
| \((13,79,19)\) | \(-12\) | \(0\) |

The zero residues follow uniformly from the recurrence. Set \(s=(p-1)/2\), \(m=2g+n-1\), and \(B(g,n)=m!\,A(g,n)\). In the recurrence for \(B\), the multiplier of \(B(g-1,n)\) is \(n^3(m-1)/12\), and the multiplier of \(B(h,j)B(g-h,n-j)\) is
\[
\frac{j(n-j)^2}{2}\binom{n-1}{j-1}\binom{m-1}{2h+j-1}.
\]
Both are \(p\)-integral. Starting from \(B(0,1)=1\), induction gives **\(B(g,n)\equiv0\pmod p\) whenever \(g>ns\)**. Indeed, each split then has \(h>js\) or \(g-h>(n-j)s\). The genus-lowering term vanishes by induction if \(g>ns+1\); at the boundary \(g=ns+1\), its multiplier vanishes because \(m-1=np\).

For \(n=p,\ g=ps+1\), we have \(m=p^2+1\) and \(\nu_p(m!)=p+1\). Thus \(p^{p+1}A(g,p)\equiv0\pmod p\). By Theorem 1.4 every scaled summand is \(p\)-integral, and cyclic rotation groups all exponent tuples except \((d,\ldots,d)\) into orbits of size \(p\). The diagonal therefore has the same zero residue: **its reduced denominator has \(p\)-exponent at most \(p\)**. This rules out the entire proposed family as a source of excess denominators, without settling the conjecture for other integrals.
