REPORT:
**No counterexample.** The stable principal specialization distinguishes the two leaf placements for all 504 binary words of lengths \(m=3,\ldots,8\), giving tree orders \(41,47,53,59,65,71\).

**Exact certificate.** Let \(D_w(q,y)=L(f)L(zg)-L(g)L(zf)\) after the common block updates \(h\mapsto B_{\rm block}(L(h)-yh)\), with \(L(z^j)=(1-q^j)^{-1}\). At \(y=1\), this is the full difference of the two stable specializations: the forbidden equal-color contribution on the edge joining the roots cancels between leaf placements. Over all 504 words, modulo \(998244353\),
\[
\prod_w D_w(3,1)^2=326829613,\qquad
\prod_w D_w(243,1)^2=382791356.
\]
Every \(1-q^j\) for \(1\le j\le71\) was invertible at both points, so either nonzero product certifies all 504 inequalities. For example, the middle–end–middle word \(010\) gave residues \(106201923\) and \(230012537\) at \(q=3\) for its two 41-vertex trees.

The common chain delayed the difference exactly as predicted: at both evaluation points, the first nonzero coefficient of \(D_w(q,y)\) was \([y^m]D_w\) for every word. That cancellation never yielded equality at \(y=1\). This rules out the proposed construction for the tested lengths, not for longer chains or for trees in general.
