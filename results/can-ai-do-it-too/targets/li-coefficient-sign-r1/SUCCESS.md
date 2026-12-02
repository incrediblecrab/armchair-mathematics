Verifier confirmed a counterexample.

CONSTRUCTION:
4.9: vertices 1 through 23; edges (i,i+1) for 1≤i≤19, plus (9,21), (9,22), (10,23). 4.6: take four otherwise vertex-disjoint paths of lengths 1, 2, 12, 15 edges and identify one endpoint of each as the common hub.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "Both questions as quoted have negative answers. For Problem 4.9, the 23-vertex CPET tree has maximum degree 4 and [e_(3,2^10)]X_T = +5. For Problem 4.6, the 31-vertex CPET spider has exactly one degree-4 vertex, but it is adjacent to only one leaf. This refutes the leaf-neighbor assertion, not the separate uniqueness question.",
  "certificate": "The first tree is the path 1–2–…–20 with added edges (9,21), (9,22), (10,23). The second has arm lengths 1, 2, 12, 15; only the length-1 arm gives the hub a leaf neighbor. For each tree, the cut recurrence tracked the root-component size and the sorted sizes of all other components. Keeping a child edge merged the two root components; cutting it closed the child's component. Reconstructing components from one witness cut mask per type verified all 1,255 integer partitions of 23 and all 6,842 of 31, with none missing. For the first tree, let A_q sum the unique odd component's size over cuts having that odd size at least 3 and exactly q even components. The computed A_0 through A_10 were (23,207,827,1928,2898,2926,2002,912,263,43,3). By Theorem 4.1 with (s,t,k)=(3,2,10), the coefficient is Σ_q (−2)^q A_q = 5. Coloring inclusion-exclusion with Newton's identities independently gave the same coefficient."
}

