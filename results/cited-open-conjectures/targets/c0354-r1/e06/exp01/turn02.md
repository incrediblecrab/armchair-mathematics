REPORT:

The strict target \(2{,}470{,}802{,}868{,}028{,}532\) is **infeasible**. The exact maximum in the proposed \(28,6,28\) table class is \(P=2{,}470{,}802{,}868{,}028{,}531\), equal to the best product size. This rules out the hypothesis, not a counterexample outside this class.

The search covered \(270^2=72{,}900\) canonical table pairs. Two reductions make that exhaustive for the maximum:

- Any feasible table \(f\) can be raised entrywise until \(f(C)=-f(C^c)\). Among masks with \(f(C)<-f(C^c)\), choose one maximizing \(|C|-2f(C)\). Any edge blocking a unit increase leads to another slack mask with potential one larger, a contradiction. Raising an entry cannot decrease the family size.
- For each adjacent core-coordinate swap, sort the values of \(a\) toward the higher mask and those of \(b\) toward the lower. This preserves the edge bounds and complement equality, and aligns the larger factors in the two affected trace terms, so their sum cannot decrease. After sorting, the counts of tables with \(f(63)=0,1,2,3\) were respectively \(1,134,134,1\). The endpoint-one tables were enumerated by branching on their shifted, increasing, 2-intersecting positive levels; the endpoint-two tables follow by the involution \(f(C)\mapsto |C|-3-f(\operatorname{rev} C)\), where \(\operatorname{rev}\) reverses the six bits.

Only endpoint pairs \((1,2)\) and \((2,1)\) reached \(P\), with one canonical maximizer each. The largest value in any other endpoint pair was \(2{,}371{,}173{,}488{,}948{,}716\).

An equality witness is obtained by taking any two-point core subset \(S\) and setting \(a(C)=|C\cap S|-1\), \(b(C)=|C\cap S^c|-2\), with complements inside the core. This is the product requiring at least 21 ones on \(28+2\) coordinates and at least 22 zeros on the other \(28+4\). Its exact size is \(T(30,21)T(32,22)=P\), independently matched by the 64-term trace sum. Across all 4,096 ordered trace pairs, the minimum common-ones bound and the minimum common-omissions bound were both exactly 12.
