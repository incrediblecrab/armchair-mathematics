REPORT:
No counterexample exists in the specified search family. Exactly **five** nonisomorphic triangle-free graphs survived the independent-7-set filter. Each has \(\alpha(G)=6\) and \(\chi_f(G)=8/3\): in each case, eight maximum independent sets cover every vertex exactly three times.

| Core order | Planar cores searched | Subdivision placements | Triangle-free placements | Placements with no independent 7-set | Tight isomorphism classes |
|---:|---:|---:|---:|---:|---:|
| 12 | 32 | 191,520 | 34,992 | 10 | 3 |
| 14 | 133 | 30,723 | 2,041 | 1 | 1 |
| 16 | 13 triangle-free | 13 | 13 | 1 | 1 |

The order-12 and order-14 core censuses were checked against independent counts of labeled connected cubic graphs before filtering for planarity. The order-16 search is exhaustive without generating cores containing triangles: deleting a cycle edge of any triangle-free cubic planar graph and suppressing its endpoints gives a connected simple planar cubic parent on 14 vertices. The search tried every reverse operation on those parents.

**Exact certificates.** Each graph is encoded in graph6. In each hexadecimal mask, bit \(v\) denotes vertex \(v\), with vertex 0 the least significant bit. Choose uniformly among the eight masks in its row, counting repetitions.

| Core order | graph6 | Number of maximum sets | Eight independent-set masks |
|---:|---|---:|---|
| 12 | `OBOGcSC_HG?R_??Gg?@?@` | 87 | `2067 28a6 4919 5688 5914 8551 92a8 a642` |
| 12 | `OIOGcSC_HG?R_??Gc??_@` | 87 | `091d 191c 6262 6443 6688 8551 92a2 98a4` |
| 12 | `O]?GOKG?[@GBG?C?__?C@` | 94 | `1662 2163 494c 5213 6891 862c 9498 a984` |
| 14 | `OAOg_S?_cA?dK??KoCB??` | 66 | `071c 071c 2887 52a2 6462 9161 9851 e888` |
| 16 | ``OIO__SC_cAOCK??K`_??X`` | 52 | `1aa2 2c38 470c 5382 5c42 8155 a071 a08d` |

Enumeration of all \(2^{16}\) vertex subsets confirmed the maximum-set counts. In every row each vertex has marginal exactly \(3/8\), and no distribution can do better at every vertex because its expected set size is at most six. This rules out the proposed obstruction for these cores and subdivisions; it does not settle the general fractional conjecture or challenge the historical attribution.
