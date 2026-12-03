REPORT:
**The four-copy terminal construction is ruled out for all three proposed interior sizes.** No rooted gadget with 8, 9, or 10 interior vertices satisfies all the local conditions. This excludes the proposed counterexamples on 35, 39, and 43 vertices; it does not settle the general \(k=3\) question or challenge the \(k=2\) theorem.

| Interior size | Reduced instances | Feasible before requiring arc-criticality | Feasible with every internal arc critical |
|---:|---:|---:|---:|
| 8 | 1 | 1 | 0 |
| 9 | 1 | 1 | 0 |
| 10 | 25 | 20 | 0 |

The counts are parameter-and-low-block instances, not individual digraphs. **All 27 final zero-dispensable-arc tests returned UNSAT, with no timeouts**, in each of two encodings. The obstruction was simultaneous arc-criticality, not an inability to achieve strong 3-connectivity or avoid interior \((3,3)\) vertices.

The key reduction was to use the interior matrix \(B=I+A(W)\). Let \(r,s\) count interior vertices of local outdegree and indegree greater than three, respectively; \(p=r+s-m\) counts vertices high in both directions. Let \(a,b\) count high exit rows and high entry columns, \(\ell\) count low-row/low-column entries of \(B\), and \(h\) count internal heavy arcs. Degree sums and the witness requirement give
\[
\max(r,s)+3p+3+\ell-a-b\ \le h\ \le r+s-a-b.
\]
For the upper bound, a heavy arc needs a sole-entry rectangle of row-plus-column size \(m-2\): either its rows avoid all exits or its columns avoid all entries. In the first case its tail owns the witness; in the second its head does. Two witnesses cannot have the same owner, since their corresponding fragment sides would both contain the terminal clique, contrary to Lemma 2.1. Thus \(\min(r,s)\ge 3p+3+\ell\), forcing \(p=0\) for \(m\le10\). Enumerating the remaining degree and port cases gave the instances above. The second encoding checked each required rectangle separately, without imposing shared-endpoint disjointness in the SAT test.

A reproducible **rejected** 10-vertex interior illustrates the gap. In vertex order \(0,\ldots,9\), its internal out-neighbor masks are `(24, 9, 3, 262, 138, 960, 804, 612, 180, 27)`, with bit \(j\) denoting head \(j\). Terminals \(10,11,12\) form a bidirected triangle, send arcs to \(0,4,6\), respectively, and receive arcs from \(0,1,2\), respectively. The local graph passes all **92** vertex-deletion checks and has no interior \((3,3)\) vertex. But all 92 checks still pass after individually removing any of exactly six arcs: \(6\to2,\ 7\to2,\ 8\to2,\ 9\to1,\ 9\to3,\ 9\to4\). It is not a counterexample.
