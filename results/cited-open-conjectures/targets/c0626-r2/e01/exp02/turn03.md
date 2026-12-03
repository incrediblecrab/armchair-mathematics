REPORT:

**The proposed family is ruled out at all four ranks.** For \(r=7,10,16,19\), every admissible sequence of length \(4r+1\) has \(N_{2r+1}(S)>0\). In fact, a zero sum always exists with at most four nonzero \(\delta_i\). Since \(2r+1=D(C_3^r)\) is divisible by \(3\) at these ranks, this tests the conjectured threshold itself. It does not settle the conjecture for other sequences.

The exhaustive check used \(x_i=v_i-\sum_jv_j\) and \(h=V^\top(\mathbf1-g)\ne0\). Since \(r\equiv1\pmod3\), \(\sum_i x_i=0\). The target for \((\sum_i\delta_i,\sum_i\delta_i x_i)\) is then \((1,0)\) without the marker and \((0,h)\) with it. Enumerating the local multiplicities \(a_i,b_i\in\{0,1,2\}\) gives exactly the allowed deviations \(\{-d_i,0,d_i\}\); each reachable target therefore certifies an actual indexed subsequence.

Two reductions make the enumeration small:

1. By Cauchy–Binet, \(V^\top U=2I\) gives two pivot rows independent in both \(U\) and \(V\). Their centered points are distinct. A zero centered pivot gives an unmarked repair with \(\delta=1\); opposite centered pivots give one with deviations \((2,-1)\). Otherwise normalize the centered pivots to \((1,0),(0,1)\).
2. If two centered points differ by \(\pm h\), equal marked \(d\)'s give a repair using opposite deviations. To avoid this for every \(t\), the zero sets of the two forms \(u_i\cdot t+g_i\) must be complementary. Their possible sizes are \(0,3,9\), so both \(u_i\)'s must vanish. Thus each pivot is the only distinct point in its \(h\)-coset, and the remaining coset contains at most two distinct points: three would require three pairwise different \(d\)'s.

At each occupied point, deleting triples of rows down to multiplicity \(1,2,\) or \(3\), while keeping the pivots, preserves \(\sum_i x_i=0\). Any repair on this reduced core extends by setting the deleted deviations to zero. Enumerating all four marker directions left **4 cores of size 4, 22 of size 7, and 7 of size 10**. For every core, one of the attainable unmarked pivot patterns \((1,1),(1,2),(2,1)\) reached \((1,0)\) for **every** assignment of the remaining \(d\)'s consistent with the reductions. The exact integer-length and ternary-residue DP left **0 of 33 cores unresolved**.
