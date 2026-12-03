REPORT:

**No counterexample exists in this family.** The exact stretched LR coefficient is \(L(M)=\binom{Mk+s-1}{s-1}\), independent of \(t\) for every \(t\ge k\). Only two parameter pairs have \(L(1)=3\), and they give exactly the conjectured branches.

| \((s,k)\) | Allowed \(t\) | \(L(1),L(2),L(3),L(4)\) | Exact \(L(M)\) |
|---|---|---|---|
| \((2,2)\) | \(t\ge2\) | \(3,5,7,9\) | \(2M+1\) |
| \((3,1)\) | \(t\ge1\) | \(3,6,10,15\) | \(\binom{M+2}{2}\) |
| \((4,1)\) | \(t\ge1\) | \(4,10,20,35\) | \(\binom{M+3}{3}\) |

Direct skew LR-tableau enumeration checked **120 coefficients**, counting **6,931 tableaux**, over \(1\le s\le5,\ 1\le k\le t\le3,\ 1\le M\le4\). All counts agreed with the formula.

**All-scale certificate.** Put \(r=M(st-k)\), \(g=Mt\), and \(V=\mathbb C^{s+1}\). Removing the common determinant twist from \(M\mu\) and \(M\nu\) makes \(L(M)\) the multiplicity of \(V_{M\lambda}\) in \(V_{M\lambda}\otimes V_{(r,0,\ldots,0,-r)}\). By Pieri, the latter factor has character \(E_r-E_{r-1}\), where \(E_d\) is the character of \(\operatorname{End}(\operatorname{Sym}^d V)\) and \(E_{-1}=0\). The multiplicity contributed by \(E_d\) is \(\dim\operatorname{End}_{GL(V)}(V_{M\lambda}\otimes\operatorname{Sym}^d V)\). Pieri is multiplicity-free, so this counts horizontal-strip extensions of size \(d\) with at most \(s+1\) rows.

By horizontal-strip interlacing, the lower \(s\) row increments \(x_i\) independently range from \(0\) to \(g\); the top row takes the remaining \(d-\sum_i x_i\) cells. Subtracting the counts for \(d=r\) and \(d=r-1\) therefore selects exactly \(\sum_i x_i=r\). The complementary increments \(g-x_i\) sum to \(sg-r=Mk\le g\), so **every** weak composition of \(Mk\) into \(s\) parts occurs. This proves the formula without extrapolation.

At \(M=1\), the count is \(1\) for \(s=1\) and at least \(s\) for \(s\ge2\). Thus cubic or higher growth requires base multiplicity at least four. The cubic near miss at \((s,t,k)=(4,1,1)\) is \((\lambda,\mu,\nu)=((4,3,2,1,0),(6,3,3,3,0),(7,6,5,4,3))\): it misses the premise by one, and increasing \(t\) cannot change that. This rules out the proposed counterexample mechanism, not a counterexample elsewhere.
