REPORT:

**No counterexample.** Across all 6,656 tree-normalized signings of the five specified bases, exactly three gave connected planar lifts. All three are nonbipartite. Their exact fractional chromatic numbers are \(28/11\), \(38/15\), and \(44/17\). The largest, \(44/17\), is below \(8/3\) by \(4/51\). Thus the double-cover hypothesis is ruled out for these five bases, not just for particular choices of fiber weights.

| Base (graph6) | Signings | Connected planar signing | Lift order \(N\) | \(\alpha\) | \(\chi_f\) |
|---|---:|---:|---:|---:|---:|
| ``MhCKK@?GO`@A@Q?h?`` | 256 | 133 | 28 | 11 | \(28/11\) |
| `MhcGGD@@G__HG@___` | 256 | none | — | — | — |
| `RUOh?cH@?C_D_?O?_A??H??g??G?Ag` | 1,024 | none | — | — | — |
| `RUOh?cH@?C_D_?O?_A??H??c??G?BG` | 1,024 | 385 | 38 | 15 | \(38/15\) |
| ``UhCGGC@?K?o?@@?A`?G?`C?C?_H??GA?D??@?`?G`` | 4,096 | 4094 | 44 | 17 | \(44/17\) |

**Reconstruction.** Use zero-based graph6 labels. Sort edges \((u,v)\), \(u<v\), lexicographically and greedily take a spanning tree in that order. Tree edges lift straight; bit \(j\) of the signing crosses the \(j\)-th non-tree edge, counting from zero in the same order. Label the copies of \(i\) by \(i\) and \(i+n\), where \(n\) is the base order. Swapping sheet labels at vertices normalizes any signing to this form, so no double cover is missed. Signing zero gives two disconnected copies of the nonplanar base.

**Exact certificates.** For each row below, choose a decimal vertex mask with probability proportional to its multiplicity, then apply a uniformly random automorphism of the lift. Bit \(v\) selects vertex \(v\). Every listed mask was checked to be independent.

| \(N\) | Mask : multiplicity | Automorphisms | Marginal at every vertex |
|---:|---|---:|---:|
| 28 | `10139786:1, 13266082:1` | 28 | \(11/28\) |
| 38 | `47874462988:6, 51977672824:2, 72279738481:2, 72279753539:3, 90634999928:4, 140943655747:2` | 4 | \(15/38\) |
| 44 | `45811076434:1, 45812262992:1` | 44 | \(17/44\) |

For orders 28 and 44 there are two equal-sized vertex orbits. The two masks meet them in \((6,5),(5,6)\) and \((10,7),(7,10)\), respectively. For order 38 the multiplicities total 19; the weighted masks hit each four-vertex orbit 30 times and each two-vertex orbit 15 times. Both give marginal \(15/38\).

These laws certify the upper bounds directly from the paper’s definition. For the matching lower bounds, exact include/exclude recursion on the lifts gave **42, 504, and 1,738 maximum independent sets**, of sizes 11, 15, and 17 respectively. Hence \(\chi_f\ge N/\alpha\), with equality in all three cases. In particular, even unrestricted vertex weights cannot separate any survivor from the conjectured bound. This finite exclusion does not prove the conjecture or challenge the \(3n/8\) independence theorem.
