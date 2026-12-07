REPORT:

**No counterexample in the specified family.** On the rank-five dual of the Fano plane extended on \(\{1,6,7\}\), exactly 10,915 height tables passed the four-cover cut and all other rank-gap-two cuts. Exact feasibility tests on the remaining intervals left 9,113 nef tables. Of these, **9,112 were big: 61 had \(Q=0\), and 9,051 had \(Q>0\)**. The sole nef table with \(Q<0\) had \((V,Q)=(0,-10)\).

One interval inequality explains why coalescing the hyperplanes did not work. On \([12,255]\), the masks \(31,108,140\), after removing mask \(12\), partition the remaining points as \(\{1,2,5\},\{6,7\},\{8\}\). Their three demands cannot exceed the available mass \(8-z(12)\). Thus nefness requires
\[
z(31)+z(108)+z(140)\le 8+2z(12).
\]
**All 40** tables with \(V>0,Q<0\) that passed the rank-gap-two cuts violated this inequality: 16 by one unit, 21 by two, and 3 by three.

The boundary is explicit. Write \(h_f=\alpha-\sum_{f\subseteq G\subsetneq E}x_G\), using bit \(i-1\) for point \(i\), and set
\[
D_s=(3-s)h_3+2h_{12}+3h_{140}+s h_{31}.
\]
Both \(D_0\) and \(D_1\) passed every interval. Moving one unit from \(h_3\) to \(h_{31}\) changes \((V,Q)\) from **\((0,-10)\)** to **\((714,0)\)**. The LLPP computation and an independent wonderful-blowup calculation agreed on both pairs. The hypothesis is exhausted for the stated parameter ranges; the general conjecture remains open.
