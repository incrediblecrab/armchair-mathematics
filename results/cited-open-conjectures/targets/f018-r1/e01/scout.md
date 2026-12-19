**The proposed \(A_4\) family can be ruled out for all four exponents, not just the suggested grid.** The useful literature result is Brändén, Haglund, Visontai and Wagner’s *Proof of the monotone column permanent conjecture*. The application below is a deduction from that theorem, not a claim that the authors studied this cluster monomial. For the two \(A_6\) families, snake graphs and quiver Grassmannians give exact tests; I do not have a counterexample or a result settling either rank in full.

**\(A_4\): real-rooted coefficient rows.** Write \(G=G_{i,j,k}\) as in the question. First fix the \(b\)-degree \(B\) and \(d\)-degree \(H\), and let \(t=a\). Put \(U=i+j+k-B-H\). For a nonempty row,
\[
[b^B d^H]G(t,b,d)
=(1+t)^{U+H-k}\sum_{r=0}^k
  \binom{k}{r}\binom{i+k-r}{U}\binom{j+r}{H}t^r.
\]
Indeed, if \(I=1+t+b\) and \(J=(1+t)d+b\), the third factor of \(G\) is \(td+b+1=(I+tJ)/(1+t)\). Expanding its \(k\)-th power gives the formula.

The sum has only real nonpositive roots. Start with \((1+t)^k\). Multiplying its coefficient of \(t^r\) by \(\binom{j+r}{H}\) preserves this root property: on any polynomial \(P\) the operation is
\[
P\longmapsto \frac{t^{H-j}}{H!}\frac{d^H}{dt^H}\bigl(t^jP\bigr),
\]
so the claim follows from Rolle’s theorem, with only roots at zero added or removed. The multiplier \(\binom{i+k-r}{U}\) works by the same argument after reversing the coefficients in degrees \(0,\ldots,k\). Finally, even when \(U+H-k<0\), the prefactor merely cancels roots at \(-1\), since the left side is a polynomial. This proves real-rootedness of the \(a\)-rows. The \(b\)-rows follow from
\[
G_{i,j,k}(a,b,d)=d^{j+k}G_{i,k,j}(b,a,d^{-1}).
\]

For the \(d\)-rows, fix \(A,B\) and put \(C=i+j+k-A-B\). Form a square matrix with \(A,B,C\) columns labeled \(a,b,c\), respectively. In the \(j\) rows put \(d\) in columns \(a,c\); in the \(k\) rows put \(d\) in columns \(a\); in the \(i\) rows put no \(d\). All other entries are \(1\). Its permanent is exactly \(A!B!C!\,[a^A b^B]G\). In row order \(j,k,i\), the marked cells form an initial segment in every column. If \(F\) is their indicator matrix and \(J_0\) is all ones, the monotone column permanent theorem gives real-rootedness of \(\operatorname{per}(F+xJ_0)\). Substituting \(x=1/(d-1)\) and clearing the denominator gives the desired real-rootedness of \(\operatorname{per}(J_0+(d-1)F)\).

Thus Newton’s inequalities give log-concavity in all three directions of \(G\). Restoring the question’s binomial multiplier preserves it: in the \(a,b,c\) directions its lower index varies by one, and in the \(d\) direction its upper index varies by one with lower index fixed. Both sequences are log-concave with zero extension. The Laurent denominator only translates the rows. **Consequently no \(p_{13}^i p_{35}^j p_{15}^k p_{05}^{\ell}\) in this seed can be a witness.**

**\(A_6\), internal triangle: snake-graph matchings.** Musiker, Schiffler and Williams’ *Positivity for cluster algebras from surfaces* supplies the perfect-matching expansion with tile heights; Fomin and Zelevinsky’s *Cluster Algebras IV: Coefficients* supplies the separation formula \(u=g+Bh\). A useful even-rank distinction is that the path exchange matrix of \(A_{2r}\) has determinant \(1\), preserved by mutation. Thus distinct **total** heights do not collapse to the same Laurent exponent after coefficient specialization. One can convolve the four matching enumerators in height coordinates and group by
\[
(h_1,h_2,h_3,\ h_4-h_6,\ h_5-h_6).
\]
With the sign convention in the question, increasing \(h_6\) by one within such a group is exactly one \(p_{04}\)-step. Test positions two apart by looking up the intervening height with default coefficient zero. This uses the matching formula for multiplicities without assuming interval support.

**\(A_6\), zigzag: interval representations and a sign test for all \(m\).** The Caldero–Chapoton cluster character gives an independent basis for the binomial oracle: a subrepresentation of a thin interval is a \(0/1\) choice respecting the arrows, and taking a power counts labeled choices. There is also a way to strengthen the proposed finite test. For fixed \(\delta\), after any height shift from \(p_{05}p_{14}\) and either neighbor shift, every long-interval height is \(t+c_s\) for a fixed integer \(c_s\). Consequently every feasible summand is **\(\binom mt\) times a rational function of \(m,t\)**: the initial factor is \(\binom m{t+c_1}\), and every transition binomial can be written with constant lower index \(\lvert c_s-c_{s+1}\rvert\).

Cancel \(\binom mt^2\) from the minor **after summing** the shifted terms. For \(t=\lfloor m/4\rfloor\) or \(\lfloor m/2\rfloor\), split by residue class; for \(t=1,m-1\), substitute directly. On each range where feasibility is unchanged, clearing positive denominators leaves a univariate polynomial sign test, decidable by Sturm’s theorem. This can certify or refute the entire proposed near-diagonal search for every \(m\), rather than extrapolating from \(12,24,48,96\); it does not cover heights outside those profiles.
