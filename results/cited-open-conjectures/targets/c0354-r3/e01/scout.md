**The five-bit switch cannot give a counterexample.** Its maximum is exactly \(83{,}877{,}152\), attained when the sole minimal masks of \(H\) and \(J\) are respectively \(\{1,2\}\) and \(\{3,4\}\). The excess is **zero**. I don’t know a certified counterexample from either of the other constructions.

**1. Five-bit switch: Katona’s intersection theorem and Harris’s inequality settle the search.** The proof below is a deduction from those classical results, not a result I’m attributing to either paper. Write \(h=|H|\), \(j=|J|\). Katona’s nonuniform intersection theorem gives \(h,j\le M(5,2)=10\). With \(c=1586\) and \(u=132\), the first private-block count is exactly
\[
f_H(s)=T(12,a_s)=c+u\bigl(7\,1_H(s)-6\,1_H(s^c)\bigr).
\]
The candidate size is \(N=\sum_s f_H(s)f_J(s^c)\). The first factor is increasing in \(s\), the second decreasing. Thus, if \(h+j\le16\), Harris’s inequality and AM–GM give
\[
N\le32(c+uh/32)(c+uj/32)\le32(c+u/4)^2=P.
\]

If \(h+j>16\), assume by symmetry \(h\ge9\). Then \(H\) contains no two-set: a two-set would force every member to contain it, giving \(h\le8\). Also, \(H\) contains every four-set: missing one would force every member to contain the remaining point, and deleting that point would leave a 1-intersecting family on four bits, of size at most eight by complement pairing.

Put \(I=|H\cap J|\) and \(D=|\{s\in H:s^c\in J\}|\). Direct expansion gives
\[
N=32c^2+cu(h+j)+u^2(85D-84I).
\]
If \(D=0\), then \(I\ge1\) since both families contain the full trace. If \(D>0\), a complementary pair must be a triple in \(H\) and a two-set in \(J\). That two-set forces \(J\) to be its full up-star, so \(D=1\) and \(I\ge2\) from the four-sets alone. Hence
\[
N\le32c^2+20cu-83u^2<32(c+u/4)^2=P.
\]
For the stated attaining masks, the construction requires eight ones on one 14-block and eight zeros on a disjoint 14-block, leaving one bit free. Every pair, including equal traces, therefore has at least \(8+8-14=2\) common ones and two common zeros. Its size is exactly \(2\cdot6476^2\).

**2. Nonnested exchange: weighted Hall deficiency via max-flow/min-cut.** A useful strengthening is that the profile cut loses nothing even against exchanges that split profiles. In the full bipartite conflict graph, \(S\mapsto w(S)-w(N(S))\) is supermodular, so the union of two maximizers is again a maximizer. Taking the union over all permutations within the four cells gives a maximizer made of whole profiles. A saturating flow would therefore rule out *every* exchange between that fixed pair of products, not just symmetric exchanges.

**3. Moving prefixes: classical shifting and the Frankl families.** The relevant uniform-layer construction is \(\{F:|F|=k,\ |F\cap[t+2i]|\ge t+i\}\), the family appearing in the Ahlswede–Khachatrian complete intersection theorem. It gives the natural comparison for each individual rank with \(t=t_{kk}\). It does **not** justify optimizing ranks independently: the theorem supplies no cross-rank guarantee for two different prefixes. The off-diagonal checks against \(t_{k\ell}\) are therefore essential.
