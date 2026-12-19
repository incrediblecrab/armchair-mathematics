REPORT:
**Complete joins along an even-order path or cycle can be pruned.** With arbitrary edges inside the bags, none gives \(R<\mathrm{rad}\) except an ordinary even path. This excludes the family at every length; it does not settle the conjecture for other graphs or for partially joined bags.

I computed \(R\) from edge degree-product histograms and the radius from graph distances for **19,706 ordered bag configurations**: \(N=2,4,6,8\) bags with maximum sizes \(4,3,2,2\), respectively, using every internal graph up to isomorphism. Exactly **3** configurations had \(R<\mathrm{rad}\): \(P_4,P_6,P_8\), each with gap \(\sqrt2-\tfrac32\). There were **5** equalities and **19,698** positive gaps.

The all-length certificate is \(2R\ge b+\ln P\). On each complete join \(ij\), average \(x\ge1+\ln x\) for \(x=2a_i a_j/\sqrt{d_ud_v}\). A vertex of internal degree \(h\) occurs in at most two joins, so its total logarithmic debit is at most \(\ln(1+h/t_i)/a_i\le h/(a_i t_i)\). Each internal edge contributes at least \(2/(a_i t_i)\) to \(2R\), paying both endpoint debits.

For even \(N\ge4\), the radius is \(N/2\): distances between distinct bags equal their base distances, and distances within a bag are at most two. Write \(F(x,y)=2xy/(x+y)\). On a cycle, \(P=\prod_i F(a_{i-1},a_{i+1})\ge1\), so \(2R\ge N\). On a path,
\[
P=2\sqrt{a_2a_{N-1}}\prod_{i=2}^{N-1}F(a_{i-1},a_{i+1}).
\]
This is coordinatewise increasing. Doubling any interior bag gives \(P\ge32/9\); tripling one endpoint gives \(P=3\); doubling both endpoints gives \(P=32/9\), starting from singleton bags. Thus all profiles dominating one of these have \(P\ge3>e\), giving \(2R>N\).

**The one missed widening is a single doubled endpoint**, for which \(P=8/3<e\). Direct edge counts give the following exact gaps, independent of \(N\):
\[
R-\mathrm{rad}=
\begin{cases}
1/\sqrt2+2/\sqrt3+1/\sqrt6-2>0,&\text{endpoint pair nonadjacent},\\
1/\sqrt2+3/\sqrt6-3/2>0,&\text{endpoint pair adjacent}.
\end{cases}
\]
Finally, for \(N=2\) the radius can be **2**, not always 1. Here \(R\ge\sqrt{n-1}\) suffices for \(n\ge5\); the only two-bag join on at most four vertices with radius 2 is \(C_4\), with \(R=2\).
