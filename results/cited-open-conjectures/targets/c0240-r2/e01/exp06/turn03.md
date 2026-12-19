REPORT:

No counterexample exists for the three Singer lines tested. In each case, the exact maximum is the size of the family of all sets containing \(B\).

| \(q\) | \(n\) | \(B\) | Exact maximum | Maximum density |
|---:|---:|---|---:|---:|
| 3 | 13 | \(\{0,1,3,9\}\) | 512 | \(1/16\) |
| 4 | 21 | \(\{0,1,4,14,16\}\) | 65,536 | \(1/32\) |
| 5 | 31 | \(\{0,1,3,8,12,18\}\) | 33,554,432 | \(1/64\) |

**Upper-bound certificates.** For each row, let \(k=|B|\) and assign these \(k\)-bit integers \(a_x\) to points \(x=0,\ldots,n-1\), in order:

- \(q=3\): `1,2,3,4,13,5,6,7,11,8,9,10,14`
- \(q=4\): `1,2,15,28,4,24,21,12,27,14,22,19,26,9,8,31,16,25,18,30,5`
- \(q=5\): `1,2,62,4,7,10,24,28,8,58,30,6,16,11,49,39,63,21,32,40,12,20,44,59,22,29,33,55,27,41,46`

Define \(D_t=\{x:\operatorname{popcount}(t\mathbin{\&}a_x)\text{ is odd}\}\) for \(0\le t<2^k\). The exact check found that **every** nonzero \(t\) hits **every** translate: all 15 hit 13 of 13 translates, all 31 hit 21 of 21, and all 63 hit 31 of 31, respectively.

Since \(D_s\triangle D_t=D_{s\oplus t}\), these masks form a subgroup of size \(2^k\) under symmetric difference. Two distinct sets in the same coset therefore differ somewhere on every translate of \(B\); their intersection contains none. A translate-intersecting family takes at most one set per coset, giving the upper bound \(2^{n-k}\). The fixed-\(B\) family attains it. This rules out the proposed counterexample route at all three parameters, without settling the conjecture for other \(B\).
