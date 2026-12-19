REPORT:

The downward refutation at \((3,14)\) is ruled out: the SAT relaxation returned a colouring of \([32]\) with **no red triangle and no standard blue \(\mathrm{AP}_{14}\)**. Thus \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{14})\ge 33\), matching the conjectured lower bound but not proving equality.

**Colouring.** Assign types in order by the word \((02)^6\,0\,4^7\,(13)^6\), where powers denote repetition. Colour an edge red exactly when its endpoint types differ by \(\pm1\bmod 5\); colour it blue otherwise. This gives 205 red edges. A red triangle would require three pairwise adjacent types on a pentagon, so none exists.

**Exact path certificate.** Let \(B_{ij}\) indicate a blue edge. For \(i<j\), let \(L_t(i,j)\) and \(R_t(i,j)\) count blue alternating paths on \(t\) vertices with extremes \(i,j\), starting at \(i\) and \(j\), respectively. Both length-2 counts equal \(B_{ij}\). Removing the first vertex gives
\[
L_t(i,j)=B_{ij}\sum_{i<h<j}R_{t-1}(h,j),\qquad
R_t(i,j)=B_{ij}\sum_{i<h<j}L_{t-1}(i,h).
\]
Summing over \(i<j\) at \(t=14\) gave **0 standard copies and 63 reflected copies** among \(\binom{32}{14}=471{,}435{,}600\) subsets. Only the standard orientation is forbidden. Its exact maximum is 13, attained on the first 13 vertices, which form a blue clique.
