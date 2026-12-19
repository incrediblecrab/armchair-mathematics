REPORT:

**No counterexample.** At the conjectured length \(49\), the exact indexed witness count is
\[
N_{28}^0(S)=N_{28}^0(B)+N_{24}^t(B),
\]
because a zero last coordinate requires using none or all four outside terms. Neither proposed family makes both summands zero.

**Frame perturbations.** All 945 had \(N_{28}^0(B)>0\) and \(N_{24}^t(B)>0\) for every one of the 4,096 targets. The smallest full count was **189,859,551**: move four copies at \(e_1\), one each to \(e_1+2e_j\) for \(j=2,3,4,5\), and take \(t=(2,3,3,3,3,0)\). The two summands are exactly \(59,359,923+130,499,628\). The unperturbed control does avoid an inner zero 28, but its minimum 24-target count is \(63,530,460\). These counts use the indexed recurrence \(A_j(u)\gets A_j(u)+A_{j-1}(u-g)\), descending in \(j\) for each term \(g\).

**Complementary-pair seeds.** For every choice of six distinct Boolean complementary pairs with the specified multiplicities, **six arbitrary additions suffice**: at inner length 38 there is already a zero 28 or every 24-target is hit. Seven additions force a zero 28 alone. At the required inner length 45, the computation certified the uniform lower bound \(N_{28}^0(B)\ge236,860\), without using the outside terms. To cover all seed choices, I normalized a heavy endpoint to zero and enumerated the 663 realizable kernels of the maps from the seed with representatives \(0,e_1,\ldots,e_5\). For a subset \(J\) of additions, deleting \(4+|J|\) seed terms of sum \(\sigma(J)\) gives a zero 28; the computation tested these layers by kernel coset.

The six-addition cutoff is **sharp**. Take representatives \(0,e_1,e_2,e_3,e_1+e_2,e_1+e_3\), giving each representative and its mate \(\mathbf1-v\) respectively \(3,3,3,3,2,2\) copies. Add three \(e_4\)'s and two \(e_5\)'s. At \(t=3e_5\), direct counting gives \(N_{28}^0(B)=N_{24}^t(B)=0\), with exactly 1,024 missing 24-targets. This produces a **41-term** sequence, eight short of 49; none of the 4,096 possible next inner terms preserves both an absent zero 28 and a missing target. The tested constructions are therefore excluded, not the general conjecture.
