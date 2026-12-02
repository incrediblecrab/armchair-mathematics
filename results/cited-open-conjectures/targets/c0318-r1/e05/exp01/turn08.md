REPORT:

**No decagon counterexample exists.** The exact maximum is **429**, attained by a fixed-ear star. The proposed cost-427 fractional cover of the 1,420 nonfans is impossible: its exact optimum is **\(1300/3=433\frac13\)**. Conditioning closes the gap. With exactly zero, one, or two fans, the respective family maxima are **427, 428, and 429**; with at least three fans the upper bound is **321**. This settles \(n=10\), not the general conjecture.

**Why the common cover fails.** Give a nonfan integer price 1 if it has exactly two ear tips at cyclic distance 4 or 5, price 3 if it has five ear tips, and price 2 otherwise. The total price is \(250+2(1160)+3(10)=2600\). Exhaustive enumeration gave the following counts of labelled cliques of pairwise chord-disjoint nonfans:

| Clique size | Count | Maximum total price |
|---:|---:|---:|
| 1 | 1,420 | 3 |
| 2 | 232,810 | 6 |
| 3 | 2,470,600 | 6 |
| 4 | 409,565 | 6 |
| 5 | 8 | 5 |

There were no larger cliques. Dividing prices by 6 gives a lower bound of \(2600/6\) on every fractional cover. The certificate below attains it.

**How conditioning proves the family bound.** Encode chords as bits starting at bit 0, in lexicographic order of \((a,b)\) with \(0\le a<b<10\) and \(1<b-a<9\). An intersecting family takes at most one member from each chord-disjoint clique.

- **Zero fans.** If the family avoids the 20 dihedral images of mask `0xfe`, the cover below bounds its size by \(\lfloor1280/3\rfloor=426\). Otherwise fix `0xfe` by symmetry. The 993 nonfans meeting it partition into 427 cliques: one singleton, 286 pairs, and 140 triples.
- **One or two fans.** Fix the fan at 0, mask `0x7f`. The 993 nonfans meeting it partition into 288 pairs and 139 triples, again giving 427 cliques. Add the selected fans. All three claimed maxima for zero, one, and two fans are attained by taking a 429-member ear star and retaining exactly that many of its two fans.
- **At least three fans.** Their apices are pairwise nonadjacent. Each triple type has 497 surviving triangulations, now **including** eligible fans. The table gives vertex-disjoint pairs of chord-disjoint survivors. Each pair excludes at least one member of the family.

| Representative apices | Multiplicity | Disjoint pairs | Family bound |
|---|---:|---:|---:|
| \(0,2,4\) | 10 | 176 | 321 |
| \(0,2,5\) | 20 | 197 | 300 |
| \(0,2,6\) | 10 | 193 | 304 |
| \(0,3,6\) | 10 | 211 | 286 |

The pairs are reproducible without a solver: scan surviving masks in increasing order and pair each unused mask with the least unused mask having bitwise AND zero, if one exists. The first 68 pairs in each row are the requested witnesses.

For the two anchored partitions, use ear bits `(0x80,0x40)` for anchor `0xfe` and `(0x1,0x40)` for anchor `0x7f`. Start a bin for each survivor containing both bits. Match the first-bit-only survivors to the second-bit-only survivors by chord-disjointness, making one bin per pair. Then match survivors containing neither bit to bins disjoint from them. With increasing mask order and the ordered Hopcroft–Karp routine in turn 7, the two matchings saturated **295 and 271** vertices respectively for `0xfe`, and **296 and 270** for `0x7f`.

**Fractional certificate.** IDs below are zero-based indices in the increasing list of all 1,430 seven-chord triangulation masks. Each comma-separated tuple is one representative clique. For a row labelled \(w\), give **each of its 20 dihedral images** weight \(w/60\), counting repeated images. The 54 representatives cover each of the 1,400 nonfans outside the `0xfe` orbit to integer multiplicity exactly 60, and no other mask. Their weights sum to \(20(1280)/60=1280/3\).

```text
10: 21,554,687 21,842,1146
15: 3,727,1206 3,664,1212 15,484,939 15,484,680 16,72,716,1294
    16,72,718,1286 17,76,947,1237 17,392,841,1376 18,79,919,1240
    22,90,718,1286 36,687,1268 37,940,1227 40,939,1219 40,931,1290
    43,147,797,1238 44,151,797,1238 45,154,875,1294 45,499,871,1119
    50,406,856,1372 54,406,828,1372 141,780,1227 160,850,1185
30: 2,665,1276 2,707,1194 3,730,1197 8,941,1278 8,941,1199
    9,47,688,1252 10,52,693,1243 11,56,721,1285 12,59,932,1240
    13,935,1211 35,505,1157 38,722,1246 39,703,1293 40,680,1223
    42,505,1379 46,564,870,1105 51,522,960,1114 64,703,1242
    65,664,1251 111,617,1176 112,979,1249 115,642,1292 138,765,1226
    139,778,1225 140,973,1227 159,616,1246 186,754,1282 188,770,1261
45: 36,943,1183 37,938,1248
```

Adding the single representative **`20: 1,14,60`** covers precisely the omitted orbit to the same multiplicity. This gives the matching upper certificate of \(1300/3\) for the full nonfan cover.
