REPORT:

**The 32-point family is excluded.** For every choice of real offsets \(a_i\) and positive gaps \(g_i\), the lift has an odd plane direction. The 30 quadrics have exactly 16 projective solutions over \(\mathbb F_{32}\): the coordinate points. None has the required two nonzero entries. This supports a positive answer to Question 1.1 for this family only.

**Exact computation.** I used \(\mathbb F_{32}=\mathbb F_2[\alpha]/(\alpha^5+\alpha^2+1)\). For \(s=1,\ldots,30\), the quadric was
\[
Q_s=\sum_{\substack{i<j\in I\\i+j=s\bmod31}}
  (\alpha^r+\alpha^{-r})^{-2}w_iw_j,\qquad r=16(i-j)\bmod31.
\]
Each sum has four unordered chords. Give \(w_i\) weight \(i\bmod31\). For each weight \(t\), I row-reduced the coefficient matrix of all \(M Q_s\) of weight \(t\), where \(M\) runs through cubic monomials. Doubling indices and squaring coefficients identifies the matrices within each doubling orbit.

| Weight \(t\), one representative per orbit | Rows | Degree-five columns | Rank |
|---|---:|---:|---:|
| \(0\) | 795 | 504 | 503 |
| \(1,5,7\) (each) | 790 | 500 | 499 |
| \(3,11,15\) (each) | 789 | 500 | 500 |

No row contains a pure power. The total rank is **15,488**, exactly \(\binom{20}{5}-16\), the number of mixed degree-five monomials. Thus every \(w_i^4w_j\) for \(i\ne j\) lies in the ideal of the quadrics. At a common zero, no two coordinates can be nonzero; conversely, every coordinate point solves all 30 equations. Degree four alone fell short by 215 dimensions.

**Why this excludes real lifts.** A nonvertical spatial secant direction occurring \(j\) times gives \(m_S(u)=32-j\) for a generic normal perpendicular to it: no three base vertices are collinear, so each collision loses exactly one level. All-evenness therefore requires even multiplicity of every normalized slope at every chord center.

A \(\mathbb Q(\zeta_{31})\)-linear specialization of the heights into that field preserves all slope equalities and can keep all 16 gaps nonzero by avoiding finitely many proper hyperplanes. Scale to minimum gap valuation zero at the prime \(\zeta_{31}\mapsto\alpha\) over 2. Each chord rectangle has integral increments \(u=g_i/\delta_r,\ v=-g_j/\delta_r\), since \(\delta_r=\zeta^r-\zeta^{-r}\) is a unit. Group rectangles by offset coset of the valuation ring and translate each coset into the ring. To extract the quadratic condition rigorously, take a \(\mathbb Z\)-basis \(e\) of the finitely generated additive group of translated offsets and increments. Send \(X^e\) to \(1+\bar e T\) modulo \(T^3\), extending multiplicatively. Then the \(T^2\)-coefficient of \(X^b(1+X^u)(1+X^v)\) is \(\bar u\bar v\), independent of \(b\). Even slope multiplicities make the sum zero, giving exactly \(Q_s=0\) for the reduced gaps.

Finally, suppose \(g_i\) were the unique unit gap. Choose \(g_j\) of next-smallest valuation \(k>0\). At their center, every other chord rectangle lies wholly in one coset modulo \(2^k\), whereas chord \(ij\) splits into two pairs in distinct cosets. In either of those cosets, translate, divide by \(2^k\), and sum the residues of the slopes with multiplicity. Every whole rectangle contributes zero, but the split pair contributes \(\overline{\pm g_j/(2^k\delta_r)}\ne0\). This contradicts even multiplicity. Thus a real all-even lift would require at least two unit gaps, precisely what the exact rank computation rules out.
