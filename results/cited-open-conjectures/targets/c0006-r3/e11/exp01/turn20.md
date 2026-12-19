REPORT:

No counterexample was found. For the prescribed mod-8 multiset, the **minimum over all orders of the maximum blue left-start AP length is exactly \(2t+2\) for every \(2\le t\le17\)**. Avoidance requires \(2t+1\). Every order has zero red triangles: three pairwise red residues would have three cyclic gaps of at least 3 summing to 8.

The unrestricted path-blocking SAT search excluded avoidance throughout that range. At \(t=17\), it reached UNSAT after 126 candidate orders, using 57,406 clique-prefix and 125,876 biclique-prefix path blocks. The unrestricted search at \(t=18\) timed out; that case is not excluded.

Both insertion seeds have exact minimum \(2t+2\) for every \(2\le t\le24\). In the forward core, inserting **5 alone** in any gap already forces the target; in the reversed core, inserting **2 alone** does so. An explicit sharp near-miss is
\[
2\,7\,(0\,1)^t\,3^t\,5\,(4\,6)^t.
\]
Interval DP gives maximum \(2t+2\) throughout the tested range. A path attaining it starts at 2, alternates the 4s in decreasing position with the 3s in increasing position, and ends at 5.

There is also an exclusion independent of the upper limit on \(t\). For \(t\ge5\), projecting onto the first two and last two occurrences of each core residue ruled out all 30 nonempty proper partitions \(A\mid A^c\) in which every copy from \(A\) precedes every copy from \(A^c\). Thus the seed strategy is dead even with arbitrary interleavings within its outer blocks. Any surviving order in the proposed family must have **\(t\ge18\)** and, after deleting the singletons, **every nontrivial cut must split some residue class**. This narrows the hypothesis but does not settle Conjecture 4.13.
