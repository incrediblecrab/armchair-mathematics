REPORT:

**None of the four actions is a counterexample.** The frame action gives an exact derangement proportion. For the other three actions, exact lower bounds already exceed \(89/325\); they are not full class-table sums.

| Transitive action | Exact result | \(325A-89B\) for the displayed fraction \(A/B\) |
|---|---:|---:|
| \(\mathrm{Th}\) on involutions | \(\delta\ge 603619970257/2191523538204\) | \(1130895433369\) |
| \(\mathrm{Co}_1/\mathrm{Co}_3\) | \(\delta\ge 30391/110880\) | \(8755\) |
| \(\mathrm{Co}_1/\mathrm{Co}_2\) | \(\delta\ge 1016721002364877/2824576634880000\) | \(79047005264265025\) |
| \(\mathrm{Co}_1/(2^{11}{:}M_{24})\) | \(\delta=4410803344/7836294375\) | \(736080887425\) |

**Thompson certificate.** Let \(t\) be an involution, \(H=C_{\mathrm{Th}}(t)=E.A_9\) with \(E=2_+^{1+8}\), and \(f(h)\) the number of involutions commuting with \(h\). Double-counting fixed points gives
\[
\delta= \mathbb E_{h\in H}\bigl[1-1/f(h)\bigr].
\]
Counting only involutions in \(C_E(h)\) gives a lower bound. Enumerating the 256 sign corrections on \(E/Z(E)\) for each quotient cycle type gave \(1942938224314/4846638594105\) for the deleted module and \(41846712266/182626961517\) for either half-spin module. Crucially, **the contribution over quotient 9-cycles was zero in all three computations**, so it can be improved without double-counting.

In fact, every \(h\in H\) of order nine has \(f(h)\ge3\). Take Sylow 3-subgroups \(S\le P\) of \(H\) and \(\mathrm{Th}\), respectively, with \(h\in S\). Here \(S=C_3\wr C_3\) has four classes of order-nine elements, each of size nine, paired without fixed points by inversion. The 3-group \(N_P(S)\) cannot permute these classes nontrivially: the permutations preserving the inverse pairing form a group of order eight. Since \(S<P\), its normalizer strictly contains it, so \(|C_{N_P(S)}(h)|\ge27\). For every involution \(u\) commuting with \(h\), the 3-part of \(|C_{C_{\mathrm{Th}}(u)}(h)|\) is at most nine: the kernel \(E\) is a 2-group and a 9-cycle has centralizer of order nine in \(A_9\). Thus every orbit of \(C_{N_P(S)}(h)\) on these involutions has size divisible by three. There is at least one such involution, namely \(t\).

At least \(5/72\) of \(H\) has order nine. Indeed, 9-cycles have mass \(2/9\) in \(A_9\), and the fraction of order-nine lifts of a given 9-cycle is \(2^{-1-d}\), where \(d\) is its fixed dimension on \(E/Z(E)\): the lifts form one \(E\)-conjugacy orbit. The deleted module has \(d=0\). On either half-spin module the two equally large \(A_9\)-classes give \(d=0,2\) in some order. To see the latter, the spin weights are \((\pm1\pm2\pm3\pm4)/2\bmod 9\); the only zero weights have minus sets \(\{1,4\}\) and \(\{2,3\}\), both of the same parity. Odd conjugation interchanges the half-spin modules. Hence the smaller order-nine mass is \((1/2+1/8)/9=5/72\). Adding its contribution to the smaller computed bound gives
\[
\delta\ \ge\ \frac{41846712266}{182626961517}
              +\frac23\frac5{72}
       =\frac{603619970257}{2191523538204}>\frac{89}{325}.
\]

**Conway certificates.** On the Leech lattice modulo two, let \(f_2,f_3,f_4\) count fixed vectors of types \(2,3,4\). Their orbit sizes were \(98280,8386560,8292375\), with stabilizers \(\mathrm{Co}_2,\mathrm{Co}_3,2^{11}{:}M_{24}\), respectively. In the frame stabilizer \(K=2^{11}{:}M_{24}\), the computation enumerated the 21 rational \(M_{24}\) cycle types with their exact masses and the Golay-code sign cosets. Dividing each \(K\)-mass by \(f_4\) gives its ambient \(\mathrm{Co}_1\)-mass. These masses sum to \(3425491031/7836294375\), whose complement is the exact frame result above.

For the other actions, transitivity gives \(\delta_i=\mathbb E_{\mathrm{Co}_1}[(f_i-1)_+]\). Thus even a subset of the frame-fixing elements gives a lower bound. For \(\mathrm{Co}_3\), just five disjoint signatures, with \((f_3,\text{ambient mass})=(4,1/56),(8,1/160),(6,1/90),(6,1/66),(2,1/22)\), certify
\[
\delta_3\ge 3/56+7/160+5/90+5/66+1/22=30391/110880.
\]
Using all frame-fixing signatures gives the stronger \(\mathrm{Co}_3\) bound \(100575383745497/256779694080000\) and the \(\mathrm{Co}_2\) bound in the table.

GAP/CTblLib and its stored fusions were unavailable, so the complete ATLAS class-label and centralizer lists were **not** obtained. The exclusions do not rely on treating the randomly discovered frameless signatures as exhaustive. This hypothesis is exhausted as a source of counterexamples; the general question remains unresolved.
