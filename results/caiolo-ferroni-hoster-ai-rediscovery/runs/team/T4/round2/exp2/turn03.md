REPORT:

**All eight H2 families are excluded.** For every integer \(m\ge3\), the dual Chow polynomial of \((U_{3,m})^{\oplus k}\oplus U_{s,n}\) has exactly \(3k+s-1\) **distinct, strictly negative** zeros for the specified \(k,s,n\). The repeated-factor hypothesis does not produce a counterexample; Conjecture 7.3 remains open in general.

I computed \(H^*\) by Propositions 4.6–4.7 on tuples of component flat ranks, then wrote \(H^*(x)=(1+x)^hG(m,x/(1+x)^2)\), where \(h=3k+s-1\). The flag-count degree bound in \(m\) is \(D=2k\) for \(n=s+1\) and \(D=2k+s-1\) for \(n=2m\). I interpolated each coefficient from \(D+1\) consecutive integers starting at 3 and checked the next integer. Each \(G\) was irreducible over \(\mathbb Q[m,t]\). Exact isolation found **no parameter zero in \([3,\infty)\)** of its leading coefficient, constant coefficient, or \(t\)-discriminant. At \(m=3\), the Sturm variations at \((-\infty,0,+\infty)\) were \((d,0,0)\), where \(d=\deg_t G\). Thus the negative-root count persists on the entire parameter ray.

A second exact certificate gives **one root per interval**, with the same rational separators for both choices of \(n\). Read each row from \(t=0\) through the listed points to \(t=-\infty\).

| \(k\) | \(s\) | \(d\) | Interior separators |
|---:|---:|---:|---|
| 2 | 2 | 3 | \(-1/16,\ -1/2\) |
| 2 | 4 | 4 | \(-1/64,\ -1/8,\ -1\) |
| 3 | 2 | 5 | \(-1/64,\ -1/16,\ -1/2,\ -1\) |
| 3 | 4 | 6 | \(-1/256,\ -1/32,\ -1/8,\ -1/2,\ -2\) |

An independent chain-formula computation verified the alternating signs: at each finite test point, **every coefficient** of \(G(3+z,t)\) as a polynomial in \(z\) has the required strict sign, starting positive at \(t=0\). The leading \(t\)-coefficient is positive throughout. This gives \(d\) disjoint negative-root intervals for every \(m\ge3\). Each negative \(t\)-root yields two distinct negative reciprocal \(x\)-roots because \(x+x^{-1}=1/t-2<-2\); when \(h\) is odd, the remaining root is \(-1\).

The predicted repeated root does leave a trace, but not a collision. The single-factor gamma root \(\lambda(m)=-(m-1)/(m+1)\) is **never** a root of the full \(G\) at an admissible integer. For \(k=3,s=4,n=5\), two gamma roots lie to its left at \(m=92\), but only one does at \(m=93\): a simple root crosses the moving reference value, while all six roots remain separated by the same rational cuts.
