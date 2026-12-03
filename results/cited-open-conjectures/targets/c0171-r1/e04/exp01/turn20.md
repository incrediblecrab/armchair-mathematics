REPORT:

**No admissible counterexample.** The witness condition is necessary, and the exact reductions left no possible parameters for a smallest counterexample. Taken together, the computations give a computer-assisted argument for \(R\ge\mathrm{rad}\) outside even paths—not merely a search that stopped at a graph-order cutoff.

Let \(G\) be a smallest counterexample, with radius \(r\). If \(v\) is non-cut, \(R(G-v)\le R(G)\), and \(G-v\) is not an even path, then
\[
\mathrm{rad}(G-v)\le R(G-v)\le R(G)<r.
\]
A center of \(G-v\) is within \(r-1\) of every survivor in \(G\), and within \(r\) of \(v\) via a neighbor of \(v\). Thus it is a center of \(G\) with **unique** farthest vertex \(v\). Distinct eligible vertices require distinct witnesses.

The even-path exception did not leave a hole. Although \(P_{2k}\) has exact deficit \(k-R=3/2-\sqrt2\) for \(k\ge2\), **every** graph obtained by attaching one new vertex to a nonempty subset of \(P_{2k}\) has \(R>\mathrm{rad}\). Writing \(t\) for the new degree and \(Q=n-2R\), the edge-type bounds gave \(Q<1\le n-2\mathrm{rad}\) for \(t\le5\), and \(Q<t-2\le n-2\mathrm{rad}\) for \(t\ge6\).

The pairing search did not assume an automorphism. For example, on vertices \(0,\ldots,9\), take the forward neighbor lists
\[
(579,\ 3468,\ 478,\ 569,\ 79,\ 68,\ 8,\ 9,\ \varnothing,\ \varnothing),
\]
where each digit denotes one neighbor. Every eccentricity is \(3\), and the unique farthest pairs are \((0,1),(2,3),\ldots,(8,9)\). The pairing takes edge \(1\,3\) to nonedge \(0\,2\). There are thirteen \((4,4)\) edges and six \((3,4)\) edges, so its exact gap is \(R-r=\tfrac14+\sqrt3>0\).

**What closed the search:** minimizing edge count after vertex count rules out a bridgeless smallest counterexample: deleting a minimum-degree-product edge strictly lowers \(R\) without lowering radius, and the even-path edge-deletion exception was checked separately. For graphs with cuts, the witness and deletion bounds reduced the problem to one nontrivial 2-connected block with pendant arms of length one, except for at most one of length two. At block maximum degree \(d\le5\), every non-cut vertex is eligible; distinct witnesses force uniform arms, and peeling one layer saves at least one unit of \(R\) for at most one unit of radius.

For \(d\ge6\), the trace and integer level bounds left only \(r=4,\ 6\le d\le10\); \(5\le r\le9,\ d\in\{6,7\}\); or \(6\le r\le10,\ d\in\{10,11\}\). Including both possibilities for a length-two arm gave **50 parameter triples**. All were excluded. The smallest certified rational lower bound on \(R-r\) was
\[
\frac{65234991359147041}{10^{18}}>\frac1{20},
\]
at \(r=9,\ d=6\) with one length-two arm. This is a lower bound for a parameter profile, not an attained graph gap. The conclusion depends on the preceding structural reductions and outward-rounded integer bounds; the final 50 checks close those reductions rather than independently enumerating all graphs.
