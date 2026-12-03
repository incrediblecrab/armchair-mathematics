REPORT:

**No counterexample.** For \(k=3,\ r=s=4\), the exact minimum over all deletion orders is **two** private vertices of indegree and outdegree 3 per petal. After replication, the minimum is therefore \(2m\) for every \(m\ge4\). Increasing the private petal size from 8 to 9 or 10 also failed to produce a zero-joint petal.

The first 10,000 deletion-order trials reached four joint vertices; 180,000 guided trials reached two. The lower bound comes from SAT, not sampling. Every terminal graph can be reached by scanning its absent arcs first. The encoding required strong connectivity after every two-vertex deletion and a separator witnessing each retained arc not already critical by degree. Using the paper’s heavy-arc forest bound and reversal symmetry, all **3 zero-joint cases** and **13 one-joint cases** were UNSAT for eight private vertices. All 3 and 6 zero-joint cases for nine and ten private vertices, respectively, were also UNSAT.

**Rebuild the minimizer.** Label the hubs \(0,1,2\) and private vertices \(3,\ldots,10\). The outgoing-neighbor masks in vertex order, with bit \(v\) denoting head \(v\), are
`[326, 261, 515, 704, 1320, 1050, 656, 100, 1081, 196, 704]`.
These include the protected hub clique. From the complete petal, scan absent non-hub-clique arcs first, then retained non-hub-clique arcs, lexicographically within each group. Replicate the private vertices and remove the six hub-clique arcs.

**Exact certificate at \(m=4\).** The resulting 35-vertex, 128-arc digraph remained strongly connected for all **631** deletion sets of size at most two. All **128** arcs were critical. For each arc \(xy\), use \(N^+(x)\setminus\{y\}\) if \(d^+(x)=3\), or \(N^-(y)\setminus\{x\}\) if \(d^-(y)=3\). The only exceptions per copy have these verified separators:

| Deleted arc | Vertices whose removal blocks tail-to-head reachability |
|---|---|
| \(0\to6\) | \(2,8\) |
| \(2\to9\) | \(0,1\) |
| \(5\to1\) | \(0,2\) |
| \(8\to0\) | \(1,2\) |

Exactly vertices **3 and 10** in each copy have degree pair \((3,3)\). Thus the shared-hub search is ruled out at the tested sizes; the computation does not settle the unrestricted \(k=3\) question.
