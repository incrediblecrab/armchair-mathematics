REPORT:

No counterexample. **At every odd slack, a shifted family containing a top anchor has size at most the best product.** The proposed two-star formula is exact for the anchor neighborhood. This rules out single-anchor branches as a source of counterexamples; it does not bound the branch with no top anchor.

**Exact checks.** For \(3\le n\le9\), I computed 80 layer optima by maximum clique, building edges directly from the paper’s intersection and union inequalities. The omission star won 3 times, the stars tied twice, and the tail star won 75 times. All 80 optima matched the formula. Checks against the full left-shift ideals of 123 realizable anchor representatives gave exactly the predicted neighborhoods. The expansion and compression checks also passed for all 1,082,556 tail fibres tested and all 13,241 nonempty intersecting cyclic-interval selections tested.

**Why the bound holds beyond the search.** Write \(g=L(a,u)\), \(S=L(a-1,u-1)\), \(v=\binom bt\), and \(K=\binom{b-1}{t-1}\). Against the even anchor, the middle-block prefix excess is maximized at the split after coordinate \(a\), so shifted compatibility gives the two caps \(|O|\le u,\ |T|\le t\). The \(gL(b,c)\) sets with \(|T|<t\) are safe. On the top layer, intersection is already at least \(a-2u=p\); union exceeds \(n-q=a+2t-1\) exactly when both omission parts and both tail parts are disjoint.

For \(u>0\), let \(I\) be an intersecting family of omissions and \(x_j\) its density at level \(j\). In a cyclic order with \(m>0\) selected \(j\)-intervals, \(m\le j\). The starts of \(i\)-intervals disjoint from a selected interval cover at least \(a-i-j+m\ge(a-i)m/j\) positions. Averaging gives disjoint-neighborhood density at least \((a-i)x_j/j\) on level \(i\). Taking the maximum over \(j\ge1\) and summing over \(i\), using \(\sum_{j\le u}j\binom aj=aS\), yields
\[
|I|\le S,\qquad |N(I)|\ge\frac{g-S}{S}|I|.
\]

Compress each tail fibre to a lex initial segment. This preserves cross-intersection: by Kruskal–Katona applied to complements in reversed coordinate order, the disjoint neighborhood of a lex initial segment is a lex final segment of minimum size. For \(0<z<1\), indices with fibre size \(>K+(v-K)z\) therefore form an intersecting family \(I_z\): two such lex fibres both contain a nonintersecting prefix of size \(K+1\). Each disjoint neighbor has fibre size \(d\le K\), hence its lex fibre is intersecting. The same circle bound on the uniform tail level gives it at least \(d(v-K)/K\) disjoint neighbors, all excluded from the large fibre. Thus \(d\le K(1-z)\). Integrating gains and losses relative to \(gK\) gives
\[
|\mathrm{top}|-gK
\le\int_0^1\big((v-K)|I_z|-K|N(I_z)|\big)\,dz
\le\max(0,Sv-gK).
\]
Both \(Sv\) and \(gK\) are attained by their respective stars. For \(u=0\) there is just one intersecting tail fibre, of maximum size \(K\).

**The adjacent product matters.** Restoring the safe sets gives \(P_u\) for the tail star. The omission-star total \(C=gL(b,c)+Sv\) can exceed \(P_u\), but not both \(P_u\) and \(P_{u-1}\). Indeed, for \(u>0\) put \(A=a-1,\ B=b,\ X=L(A,u-1),\ Y=L(B,c),\ \alpha=\binom Au,\ \beta=\binom B{c+1}\). Pascal’s identity gives
\[
B(C-P_u)=\beta[(q-1)X-(c+1)\alpha],\qquad
A(C-P_{u-1})=\alpha[(p-1)Y-u\beta].
\]
Both brackets cannot be positive: telescoping binomial coefficients gives \(u\alpha\ge(p+1)X\) and \((c+1)\beta\ge(q+1)Y\). Of 176,000 exact adjacent comparisons, \(C\) beat only the previous product 83,799 times, only the current product 75,599 times, and neither 16,602 times. Complement and coordinate reversal give the odd-length anchor bound.

At slack 11, for example, \((n,p,q)=(16,2,3)\), \(u=2\) gives 3,872 safe sets and top-star sizes 1,260 and 1,848. The exact neighborhood optimum is therefore **5,720**, equal to the best product, one short of a counterexample. At \((17,3,3)\) the corresponding best anchored total is **7,540**, also a product tie. At \((15,2,2)\) no top anchor is realizable at all: \(u+c=5>p+q\).
