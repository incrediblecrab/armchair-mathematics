REPORT:

The long-root normalizer action is **not a counterexample**. For \(G=F_4(2)\) and \(H=\Omega_8^+(2):S_3\), the degree is \(3{,}168{,}256\). Four disjoint sets of derangements give the exact lower bound
\[
\delta(G/H)\ \ge\ \frac1{13}+\frac2{17}+\frac1{14}+\frac1{16}
=\frac{8131}{24752}
=\frac{89}{325}+\frac{33819}{618800}.
\]
This certifies at least \(1{,}087{,}700{,}808{,}499{,}200\) derangements, without requiring full class fusion.

| Elements counted | Exact proportion of \(G\) | Why they miss \(H\) |
|---|---:|---|
| Order 13 | \(1/13\) | \(13\nmid |H|\) |
| Order 17 | \(2/17\) | \(17\nmid |H|\) |
| Order 28 | \(1/14\) | No transposition preimage in \(H\) has order-28 elements |
| Regular unipotents, order 16 | \(1/16\) | No transposition preimage in \(H\) has order-16 elements |

The semisimple computation enumerated \(F_4\) Weyl orbits on simple-root coordinates modulo \(p\), retaining those invariant under doubling. It gave one order-13 class with centralizer 13, two order-17 classes with centralizer 17 each, and two order-7 classes with centralizer \(C_7\times\mathrm{SL}_3(2)\) each. Enumeration in \(\mathrm{SL}_3(2)\) gave 42 elements of order 4. Every order-28 element has unique commuting 7- and 2-parts, so its total mass is \(2\cdot42/1176=1/14\).

This screen includes triality: an element of order 16 or 28 maps trivially or to a transposition in \(S_3\), so lies in one of the three conjugate preimages \(O_8^+(2)\). In dimension eight over \(\mathbf F_2\), a unipotent has order at most 8. An isometry of order 7 uses a dual pair of distinct irreducible 3-spaces; its centralizer on that pair has odd order, and the remaining 2-space cannot support order 4. Thus neither order can occur in \(H\).

Finally, the product of the four simple-root generators had nonidentity eighth power and identity sixteenth power. It is regular unipotent. Each split Borel contains \(2^{20}\) regular unipotents among its \(2^{24}\) elements, each in a unique Borel, giving the last mass. The suggested order-32 contribution is actually zero: squaring doubles the minimum root height in the Sylow unipotent filtration, and the highest \(F_4\) root has height 11. This excludes the proposed action, not a counterexample elsewhere.
