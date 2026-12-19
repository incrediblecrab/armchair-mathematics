REPORT:

**No counterexample.** For \(k=2,3\) and every \(1\le t_0,t_1,t_2\le4\), the three-block rings that lose a simultaneous maximum lose **exactly one**. None can repair its odd girth cheaply enough to violate the conjecture with the prescribed weights.

| \(k\) | Ordered profile triples losing a maximum | Budget needed for a counterexample | Minimum repair cost among planar rings losing a maximum |
|---|---:|---:|---:|
| 2 | 9,344 | \(C\le1\) | **6**, attained |
| 3 | 25,016 | \(C\le3\) | **Between 4 and 8**; 8 attained |

The budget decision is exhaustive in both rows. I enumerated cofacial ordered terminal quadruples, including those available only in alternative embeddings. Cofaciality is necessary: outside any one block, the two other blocks contain a connected subgraph adjacent to all four terminals. For every triple of maximum-set profiles with no common maximizing trace, the 64-trace calculation found a compatible trace within one of the sum of the three maxima.

At \(k=2\), exact short-cycle covering through cost 6 gave the sharp minimum in the table. At \(k=3\), an optimistic test let a private-edge repair lengthen *every* non-direct terminal path in its block. This excluded 92,096 of 93,008 ordered terminal-path types at budget 3. The remaining 912 types formed 21 symmetry classes; none survived when the effects of actual private-edge choices on the paths were imposed. The separate search for the *minimum* above budget tested 661,933 truncated-graph orbits before timing out, so 8 is not claimed sharp.

**Rebuildable repaired examples.** Each uses three copies of \(A(k,1)\). Number blocks \(i=0,1,2\). Identify each listed terminal tuple, in order, with seam vertices \((2i,2i+1,2i+2,2i+3)\bmod 6\); label every other local vertex \(v\) by \(6+40i+v\). Repair entries are \((u,v,r_e)\); unlisted entries are zero.

| \(k\) | Terminal tuples in block order | Repair | Odd girth | \(M_0,C,W,M\) | \(kW-(2k+1)M\) |
|---|---|---|---:|---|---:|
| 2 | `(4,2,0,1); (2,0,4,1); (2,0,4,1)` | `(1,4,1); (3,5,2)` | 7 | \(14,6,48,20\) | \(-4\) |
| 3 | `(2,0,4,1); (1,6,3,0); (3,1,6,0)` | `(0,3,1); (0,93,1); (1,5,1); (2,48,2); (3,53,1)` | 9 | \(20,8,64,28\) | \(-4\) |

Here are the exact trace tables for those examples, compressed as deficits from \(M_0\): `0` is a maximizing trace and `-` is infeasible. Let \(x,y,z\in\{0,1,2,3\}\) be the two-bit selection masks on seam pairs \((0,1),(2,3),(4,5)\), respectively, with the first vertex the low bit. Each row fixes \(x\); groups index \(y\), and characters index \(z\), both in increasing order.

| \(x\) | \(k=2\) | \(k=3\) |
|---:|---|---|
| 0 | `2200 10-- 01-- ----` | `2210 21-- 0100 00--` |
| 1 | `2110 20-- 00-- ----` | `1200 00-- ---- ----` |
| 2 | `1--- 0--- ---- ----` | `00-- 10-- ---- ----` |
| 3 | `0--- 0--- ---- ----` | `01-- 00-- ---- ----` |

The repaired maximum is exactly \(M=M_0+C\): an original independent set extends by \(r_e\) internal vertices per repaired edge. Conversely, selecting both old endpoints costs at least one internal vertex relative to that allowance, enough to pay for deleting the cheaper endpoint. Thus the loss of one simultaneous maximum is real, but the repair cost consumes its entire advantage. **This rules out the proposed certificate for this family, not other weights or the conjecture itself.**
