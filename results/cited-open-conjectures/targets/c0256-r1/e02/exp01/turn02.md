REPORT:

**No admissible odd part extends to an 81-element cube-free set modulo 128.** The exact maximum is **80**, attained by all residues congruent to \(1,3,4,5,7\pmod 8\), a set already cube-free modulo 8.

The forced-pair reduction leaves four branches, where \(x,2x\) are both selected. Enumerating all cyclic omission-gap patterns gave:

| Normalized \(x\) | Selected odds | Required evens | Odd-index translation classes | Odd masks, all phases | Surviving classes |
|---:|---:|---:|---:|---:|---:|
| 2 | 41 | 40 | 3,234 | 206,976 | 0 |
| 2 | 42 | 39 | 12 | 736 | 0 |
| 4 | 41 | 40 | 3,256 | 208,384 | 0 |
| 4 | 42 | 39 | 16 | 1,024 | 0 |

The exclusion uses cubes with just one odd generator. For odd-index set \(J\), put \(H_k=J\cap(J-k)\), with indices modulo 64. If \(b\in H_k-H_k\), some \(j,j+b\in H_k\). Selecting even indices \(k,b,k+b\) would then complete \(B_3(2k,2b,2j+1)\). This test is invariant under translation of \(J\), so testing one representative covers every phase without assuming that translates of the full set are cube-free.

If \(|H_k|>32\), its difference set is all of \(\mathbb Z_{64}\); since more than 32 evens are required, some \(b,b+k\) must both be selected, ruling out \(k\). For the remaining available indices \(U\), conditional on selecting \(k\), each disjoint forbidden pair \(\{b,b+k\}\subseteq U\) costs at least one selection. A matching of size \(m\) therefore bounds the even count by \(|U|-m\). Iterating these exclusions eliminated all **6,518** classes: each lost a forced index or had too few available evens. No SAT search was needed. This exhausts modulus 128, not larger powers of two.
