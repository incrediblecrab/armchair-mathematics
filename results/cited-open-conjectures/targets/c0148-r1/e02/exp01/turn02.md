REPORT:
Neither \(\mu=(3,3,2)\) nor \(\mu=(4,3,1)\) gives a counterexample. For both shapes, the exact computation certifies that **every Schur coefficient of \(q^{Bm}J_\mu(x;q,q^{-m})/(q-1)^8\) belongs to \(\mathbb Z_{\ge0}[q]\) for every integer \(m\ge1\)**. This includes the previously omitted block \(h=0\). The negative-coefficient hypothesis is ruled out for these shapes; Wilson’s general conjecture remains open from this test.

| \(\mu\) | \((D,B)\) | \(1\le m\le D\): nonzero Schur polynomials / tested | \(s<D\): positive Newton coefficients / tested | \(D\le s<m\): positive mixed Newton coefficients / tested |
|---|---:|---:|---:|---:|
| \((3,3,2)\) | \((7,15)\) | 68 / 154 | 7,810 / 19,712 | 4,805 / 12,672 |
| \((4,3,1)\) | \((9,13)\) | 120 / 198 | 12,087 / 22,176 | 5,728 / 11,088 |

All remaining Newton coefficients were **zero**, not negative. In the \(h=0\) interior alone, 80 of 792 mixed differences were positive for \((3,3,2)\), and 112 of 792 for \((4,3,1)\). For small \(m\), exact division gave zero remainder throughout and respectively 3,706 and 7,268 positive scalar coefficients, with none negative.

**Why this covers all \(m\) and degrees.** For each of the 22 partitions \(\lambda\vdash8\), I computed \(c_{ab}=[q^at^bs_\lambda]J_\mu\) by enumerating the fillings in (2.3) and applying (2.4) in the power-sum basis. At degree \(d=hm+s\), the normalized coefficient is exactly
\[
\sum_{a,b:\,u\ge0}c_{ab}\binom{u+7}{7},
\qquad u=(h-B+b)m+s-a.
\]
For \(m>D\) and fixed \(s<D\), the contributing set is constant, so eight forward differences of orders \(0,\ldots,7\) starting at \(m=D+1\) determine the polynomial. For \(D\le s<m\), setting \(s=D+i,\ m=D+i+j+1\) fixes the contributing set on the whole quadrant \(i,j\ge0\). The polynomial has total degree at most seven, so its 36 mixed differences of orders \(r+t\le7\) are its complete coefficients in the basis \(\binom{i}{r}\binom{j}{t}\). Their nonnegativity certifies the entire quadrant, not just the evaluation grid.

There is no unchecked tail: the shifted numerator’s derivative of order \(r<8\) at \(q=1\) is a polynomial in \(m\) of degree at most \(r\). Exact division verified its vanishing at \(m=1,\ldots,8\), hence it vanishes identically. The quotient therefore has degree at most \(Bm+D-8<(B+1)m\) for \(m>D\), so the tested blocks \(0\le h\le B\) exhaust its support.
