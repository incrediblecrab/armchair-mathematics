{
  "action": "deepen",
  "reason": "At s=10, the Gewirtz graph gives an explicit (56,11,2) biplane without a catalogue lookup. Its signing test needs only 280 binary variables and assumes no symmetry of the signs.",
  "hypothesis": {
    "idea": "The closed-neighborhood matrix B=I+G of the Gewirtz adjacency matrix G may admit a signing W with WWᵀ=11I.",
    "why": "The graph has parameters (56,10,0,2), so BBᵀ=9I+2J. Normalize the diagonal signs to +1. Adjacent rows then force opposite signs on the two directions of their edge, leaving one bit per undirected edge. Each nonadjacent row pair imposes one XOR equation on the four edges through its two common neighbors.",
    "compute": "In PG(2,4), take the PSL(3,4) orbit of the six-point set {(1,t,t²): t∈F₄} ∪ {(0,1,0),(0,0,1)}. Join disjoint orbit members and verify the graph parameters. Solve the edge-sign equations over F₂, tracking row operations. If consistent, output the signs and lift W by replacing +1 with I₂, −1 with the 2×2 swap, and 0 with a zero block. Verify the resulting 112×112 incidence matrix has all row and column sums 11 and AAᵀ=10I+J−P for the antipodal pairing P. If inconsistent, output a subset of equations whose XOR is 0=1; this excludes only the Gewirtz support."
  }
}
