REPORT:

All four actions are excluded as counterexamples. Using ATLAS local centralizers and class multiplicities as inputs, I obtained these exact lower bounds. The Monster bounds count **only odd-order derangements**; the Baby Monster bounds also use even orders.

| Group | Involution class acted on | Certified derangement proportion |
|---|---|---:|
| Baby Monster | \(2A\) | \(\delta\ge 20112814/71881095>89/325\) |
| Baby Monster | \(2B\) | \(\delta\ge 1807531/6117943>89/325\) |
| Monster | \(2A\) | \(\delta\ge 1318173961039538/4697190493546005>89/325\) |
| Monster | \(2B\) | \(\delta\ge 60990649913771926/220767953196662235>89/325\) |

The counting rule is that \(g\) fixes a point of type \(T\) precisely when \(C_G(g)\) contains an involution of type \(T\). If \(p\) divides \(|G|\) exactly once, then \(C_G(u)=\langle u\rangle\times J\) for \(u\) of order \(p\). The elements whose \(p\)-part is conjugate to \(u\) have mass \(1/p\): for each conjugate of \(u\), there are exactly \(|J|\) choices of commuting \(p'\)-part.

**Baby Monster.** For \(2B\), primes absent from \(2^{1+22}.\mathrm{Co}_2\) give the disjoint sum
\[
1/13+1/17+1/19+2/31+2/47.
\]
For \(2A\), the absent primes give \(2/23+2/31+2/47\). Four further missed orders contribute \(1/44+1/55+1/39+1/52\). To distinguish the involution type, use \(C_B(11A)=11\times S_5\) and \(C_B(13A)=13\times S_4\). In both symmetric factors a commuting \(2A\) must be a transposition. At 11 this follows because the stabilizer contains order 33 and its Sylow 11-subgroups are conjugate. At 13, the computed Coxeter torus has order 13 in simple \({}^2E_6(2)\), and none of the 72 roots vanishes on its generator. Its centralizer in the full stabilizer therefore has order at most 52, ruling out a double transposition. Enumerating permutations commuting with no transposition gives the 4- and 5-cycles in \(S_5\), and the 3- and 4-cycles in \(S_4\), yielding the four stated contributions.

**Monster.** A common missed odd-order subtotal is
\[
S=1/29+1/41+2/59+2/71
 +1/51+2/119+1/57+2/95+2/69+2/93+1/117.
\]
The first four terms count disjoint prime-divisible subsets with no commuting involution. The next six come from enumerating elements with odd centralizer in the respective complement factors \(L_3(2),A_5,S_4,S_3\) at primes \(17,19,23,31\). The last term is one order-39 class: a regular unipotent in the \(L_3(3)\) factor of \(C_M(13A)\) has centralizer 9.

For \(2A\), add \(1/39\) from order-39 elements with **\(13B\)-part**, disjoint from the \(13A\) term. No \(13B\) lies in \(2.B\): its ambient centralizer has 2-part 8, whereas the unique odd lift of a Baby Monster 13-element has centralizer in \(2.B\) with 2-part 16. In \(13^{1+2}:\mathrm{SL}_2(3)\), each of the eight order-3 complement elements has \(13^2\) order-3 lifts, giving mass \(8\cdot13^2/(24\cdot13^3)=1/39\). For \(2B\), instead add \(2/94\): the two order-47 classes have centralizer order 94 and 47 is absent from \(2^{1+24}.\mathrm{Co}_1\).

These are exclusion certificates, not complete missed-class lists or exact values of \(\delta\). No possible fusions were pooled. The four actions are consistent with Question 2.24; they do not prove the universal bound.
