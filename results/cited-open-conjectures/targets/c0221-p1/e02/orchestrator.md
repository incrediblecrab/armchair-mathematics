{
  "action": "deepen",
  "reason": "The earlier tests isolated mixed derivatives and unequal column residues. Combining them in one block tests whether the mixed equations obstruct a classical harmonic from deforming. A rank jump in that block alone settles the conjecture.",
  "hypothesis": {
    "idea": "Test G(2,1,4) with two rows, ordered column parities (0,0,1,1), and bidegrees (5,5) and (6,6).",
    "why": "The deformation weights depend on the residual column total, so mixed derivatives can reach the same target with different weights from even and odd columns. The parities are preserved by every constraint. No other parity block can offset a loss of nullity, since specialization at zero cannot increase rank.",
    "compute": "In divided powers, index columns by exponent arrays A of the chosen bidegree and parities. For every feasible positive even-order d, add 1+q|C_j| to entry ((d,C),A) whenever lowering column j of A by d gives C. Split by the two column swaps preserving parity. In each symmetry block compute r=rank_Q M(0), then screen M(1) and M(2) modulo 101 for rank greater than r. On a hit, retain the exact classical rank certificate and the row and column indices of an (r+1)-minor with nonzero modular determinant. On a miss, report it as a screen, not proof of a formal tie."
  }
}
