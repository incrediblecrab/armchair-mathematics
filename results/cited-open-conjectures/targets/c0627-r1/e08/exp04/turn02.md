REPORT:

**No counterexample exists in the five-cycle height family.** All \(8^8=16{,}777{,}216\) height assignments give \(N_8=0\) but \(N_{56}>0\) at the conjectured threshold \(98\). In fact, every assignment admits at least **678 distinct 56-term zero-sum multiplicity profiles using only even counts**. This rules out the hypothesis, not a counterexample elsewhere.

**Rebuildable certificate.** Order the edges and triples as \(01,12,23,34,40,012,123,234\), and set
\[
u=(2,3,3,3,2,0,0,3),\qquad v=(1,3,1,1,1,3,3,3).
\]
Use the six vectors \(c=u,v,u+v,-u+v,-u-2v,2u+v\), reducing each coordinate to \(\{0,1,2,3\}\). For each \(c\), set \(x_i=(-\sum_{j:\,i\in j}c_j)\bmod 4\) in the same residue range and \(o=28-\sum_j c_j-\sum_i x_i\). The six origin counts are respectively \(3,1,0,2,3,3\). Thus each doubled profile \(2(o,x,c)\) respects cap seven, has length 56, and sums to zero in all five projected coordinates.

For any height assignment \(h\), put \(s=u\cdot h,\ t=v\cdot h\bmod 4\). For all 16 pairs \((s,t)\), at least one of
\[
s,\quad t,\quad s+t,\quad -s+t,\quad -s-2t,\quad 2s+t
\]
is zero modulo four. The corresponding doubled profile therefore has height \(2c\cdot h=0\bmod 8\). These six profiles alone certify the entire family.

The exhaustive count found **6,423** projected even profiles; across the \(4^8\) low-height classes, between **678 and 6,423** survived the height condition. For the explicit lift \(h=(1,5,1,5,5,2,6,2)\) of a minimizing class, unrestricted enumeration gave **476,521** zero-sum profiles. Weighting each by \(\prod_g\binom{7}{m_g}\) for its selected counts \(m_g\) gives the exact indexed count **\(N_{56}=28,226,519,275,066,558,216,813\)**.
