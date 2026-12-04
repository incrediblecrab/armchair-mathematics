REPORT:

**No counterexample at \(s=15\) arises from either specified projection of \(QR(128)\).** Even after pooling all 35 tetrads on each deleted set \(H\), a point pair occurs in fewer than two blocks. A \(2\!-\!(121,16,2)\) biplane must cover every pair exactly twice, so this rules out all 30 simplex choices on each \(H\), without assuming any automorphism of the biplane.

| Deleted coordinates \(H\) | Distinct projected blocks in union | Witness pair | Blocks containing pair |
|---|---:|---|---:|
| \(\{\infty,0,1,2,3,4,5\}\) | 574 | \(\{15,77\}\) | 0 |
| \(\{\infty,0,1,2,4,8,16\}\) | 573 | \(\{5,114\}\) | 1 |

The unique block in the second row is \(\{3,5,14,29,30,40,41,42,58,59,64,78,83,86,93,114\}\). Neither pool reaches the signing stage.

**The test exhausts the weight-20 shell, not just the sampled seeds.** Using translates of the nonzero squares modulo 127, extended by the parity coordinate \(\infty\), sums of one through five systematic rows gave respectively \(0,7,24,133,566\) weight-20 words. All belonged to one orbit of size 56,896. It can be rebuilt by closing the following support under \(x\mapsto x+1\) and \(x\mapsto-1/x\):
\[
\{6,9,19,37,57,64,65,66,69,73,78,79,82,90,96,99,100,102,105,110\}.
\]

For the completeness check, the two 64-cycles of \(x\mapsto3-1/x\) were verified to be information sets. By double transitivity, the intersection size of a random group image of any 20-set with the first cycle has mean \(10\) and variance \(540/127>4\). Thus some image meets one cycle in at most seven points. For a nonzero codeword that intersection is nonempty, so a cycle shift can put one of its points at a fixed anchor. On **each** cycle, exhaustive enumeration of the 75,611,761 anchored subsets of sizes 1 through 7 gave weight-20 counts \((0,0,0,8,65,135,462)\), exactly the known-orbit counts in every size. No second orbit was missed.

These two projections are therefore excluded outright. The computation does not exclude other deleted sets or other constructions at \(s=15\); Payne’s conjecture remains consistent with the result, not proved by it.
