REPORT:

**None of the three involution actions is a counterexample.** Exact lower bounds suffice to exclude all three. The ambient GAP character tables were unavailable, so the counts below are **lower bounds**, not exact values of \(D\) or complete missed-class lists.

| Group | Lower bound on \(\delta\) | Lower bound on \(D\) | Lower bound on \(325D-89|G|\) |
|---|---:|---:|---:|
| \(O'N\) | \(2030/6479\) | \(144382694400\) | \(5911795653120\) |
| \(Ly\) | \(813368/2536017\) | \(16602467616000000\) | \(788701043844000000\) |
| \(Th\) | \(23951562679/87195225600\) | \(24926905664176128\) | \(24855334836633600\) |

Each group has one involution class, so conjugation on involutions is transitive. An element fixes an involution exactly when its centralizer has even order. Thus every derangement class has size divisible by the full \(2\)-part of \(|G|\), which gives the integer rounding used above.

For **\(O'N\)**, the self-centralizing classes of orders \(11,19,31\) alone contribute \(1/11+3/19+2/31=2030/6479\). For **\(Ly\)**, orders \(31,37,67\) contribute \(5/31+2/37+3/67\). Elements of order divisible by \(11\) have mass \(2/11\); only orders \(22\) and \(11\) among them can meet the involution stabilizer \(2.A_{11}\), with masses \(1/11\) and at most \(1/33\), respectively. This adds at least \(2/33\) of disjoint derangements.

For **\(Th\)**, the calculation used \(H=C_G(t)=2_+^{1+8}.A_9\). Every even-order element has a unique involution in its cyclic subgroup, so its contribution to the ambient *non*-derangement proportion can be counted in \(H\) by requiring that involution to be \(t\). For odd-order \(h\in H\), the corresponding weight is \(1/f(h)\), where \(f(h)\) counts the involutions commuting with \(h\). Enumerating the 512 lifts per \(A_9\) representative gave lower bounds \(68479033/173995008\) on the vector module and \(2909217/13181440\) on either spin module. For a \(p\)-power element, \(f(h)\equiv976841775\pmod p\) by orbit counting. On odd lifts of cycle types \(9,\ 5.1^4,\ 7.1^2\), this improves the spin bound by \(5/108+1/150+1/980\), giving the tabled bound.

All three integer margins are strictly positive. This rules out the proposed actions, not other actions of these groups or a counterexample to Question 2.24 elsewhere.
