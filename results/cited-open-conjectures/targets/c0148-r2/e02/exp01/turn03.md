REPORT:

**No counterexample exists for either \(\mu=(4,3,1)\) or \(\mu=(3,3,2)\).** The exact computation certifies every Schur coefficient at every degree for every integer \(h=-k\ge1\). This rules out the interior-ray hypothesis for these two inputs, but does not settle Wilson’s conjecture for other partitions.

| \(\mu\) | \((A,W)\) | Nonzero Schur targets out of 22, before specialization | Positive leading pieces | Interior mixed differences tested | Boundary polynomials tested | Small-\(h\) coefficients tested |
|---|---:|---:|---:|---:|---:|---:|
| \((4,3,1)\) | \((9,13)\) | 14 | 182 | 6,552 | 1,960 | 8,442 |
| \((3,3,2)\) | \((7,15)\) | 10 | 150 | 5,400 | 1,280 | 4,200 |

I computed the Schur numerators \(N_\lambda(q,u)=[s_\lambda]u^WJ_\mu(X;q,u^{-1})\) from the filling formula (2.3), applying \(p_r\mapsto(u^r-1)p_r\) as in (1.4). Rational root isolation found that every nonzero interior piece, **including \(v=0\)**, has a strictly positive \(h^7\) coefficient throughout \(0<\theta<1\). On the three requested slopes \(1/3,1/2,2/3\), none of the 996 full ray polynomials was negative at an admissible integer parameter. Some coefficients on the \(2/3\) ray were zero at the first admissible parameter.

**The finite-\(h\) certificate covers all slopes, not just those three.** In each gap \(A<s<h\), set \(s=A+1+i\) and \(h=s+1+j\). The exact binomial sum is then a polynomial of total degree at most seven in \(i,j\). All 11,952 mixed forward differences at \((0,0)\), through total order seven, were nonnegative. They are the coefficients in the basis \(\binom{i}{r}\binom{j}{t}\), proving nonnegativity at every integer point in every gap. For example, with \(\mu=(4,3,1)\), \(\lambda=(3,2,2,1)\), \(h=2j\), and \(d=5j\), the coefficient at \(j=10\) is exactly **521,386,724**; its successive forward differences of orders one through seven there are \(521759378,395397446,223451219,91355311,25552754,4378565,346900\).

For the remaining degrees, all boundary polynomials \(d=vh+s\), \(0\le s\le A<h\), had nonnegative forward differences at \(h=A+1\). For \(1\le h\le A\), direct exact division by \((1-q)^8\) gave no negative coefficient. The numerator moment identities \(\sum_{a,b}N_{ab}a^r b^t=0\) for \(r+t<8\) verified divisibility for every \(h\), so no degrees beyond \(Wh+A-8\) are omitted.
