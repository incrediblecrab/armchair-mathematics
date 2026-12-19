REPORT:

**The rotation-only hypothesis is ruled out.** No signable \(2\!-\!(121,16,2)\) biplane admits an automorphism acting as a 16-cycle on the blocks through a point. No reflection was required, and signs were independent on every translate. This gives no counterexample to Payne’s conjecture; it leaves unrestricted \(s=15\) open.

With the short seed’s diameters normalized to \(\{0,4\}\) in \(\mathbb Z_8\), there were 152,846 degree-correct seeds. Exactly 4,768 met every distinct translate in two edges. Marking a compatible fixed step gave 14,464 choices in 912 affine classes. Only **8 classes** satisfied the rectangle XOR equations on the pencil, fixed factor, and short orbit.

Every completion needs a full-orbit seed with diameter labels at distance 2. Choose its translate with labels \(\{0,2\}\). A decisive filter came from weighting diameter column \(a\) by \((-1)^a\): every nondiameter column meets each diameter column twice, so its weighted inner product is zero. At step \(d\), this gives
\[
1+(-1)^d+2h_d+2b_d=0,
\]
where \(h_d,b_d\) count even starts minus odd starts in the short and distance-2 seeds, respectively, with short starts taken modulo 8. The distance-1 and distance-3 diameter pairs cancel. This left five step-count profiles per class. Across the eight classes, 128 projected seeds gave 585 degree-correct lifts modulo the half-turn. Just **28** passed every required row-intersection test, and **none** passed signing.

For all 28, elimination produced an odd set of the paper’s rectangle equations whose left sides XOR to zero: an exact \(0=1\) certificate. In 14 cases three equations sufficed because three rows shared the same two columns. For example, take short step masks \((5,32,24,36,0,0,0)\) and full step masks \((553,4608,0,128,33024,12290,49152)\), where bit \(i\) at step \(d\) selects \(\{i,i+d\}\) modulo 16, together with its half-turn for the short seed. The pencil row at 0 and both untranslated seeds share columns \(\{0,1\}\) and \(\{0,8\}\). Summing their three row-pair equations counts each flag twice but gives right side 1. The other 14 cases had no repeated column pair on three rows and failed by longer XOR certificates. Thus the obstruction occurs before a \(242\times242\) lift exists.
