[
  {
    "idea": "Test whether independent column Euler shifts destroy a middle-degree harmonic in one set. Take G(65538,6), exponents r_j+65538a_j with sum(a_j)=7, initially r=(0,17,283,4099,17921,49157).",
    "why": "Compressed degree 7 is the first degree beyond the last basic invariant, and the classical kernel has dimension 101 rather than the single top-degree line tested in the log. Modulo 65537, varying the residues independently varies all six Euler shifts without increasing the matrix size.",
    "compute": "In divided powers there are 792 source columns. At zero the full compressed stack is the ordinary S6 harmonic stack, so its rank is 792−101=691, where 101 is the coefficient of z^7 in the S6 coinvariant Hilbert polynomial. At q=1 stack just orders m and 2m: the matrix is 714 by 792, with entry 1+r_j+b_j modulo 65537 when lowering to compressed exponent b. Screen the stated tuple, then several other residue tuples.",
    "progress_signal": "A nonzero 692-minor modulo 65537 certifies loss at formal q. Save the residue tuple, row and column indices, and determinant residue. The classical comparison is with the full stack, not its two-order truncation."
  },
  {
    "idea": "Test S7 with three sets in row highest weight (3,2,2), selecting mixed signs under the column swaps (12),(34),(56).",
    "why": "This row type cannot occur in two sets, and a mixed swap character excludes the previously tested column-sign representation. The first-order equations can be removed exactly, isolating whether the quadratic and cubic equations lose a classical solution.",
    "compute": "Use the 840 semistandard tableau products of shape (3,2,2) in the six difference columns X_j−X_7: each product uses two 3-by-3 minors and one first-row entry. Project to swap signs (−,+,+) and (−,−,+), retaining independent columns. At parameter q multiply each monomial of column totals c_j by the product over j and 0≤h<c_j of (1+qh)^(-1). This conjugates the first-order lowering equations to ordinary translation invariance, so the scaled basis spans their entire highest-weight sector. Stack all orders 2 and 3; higher orders vanish because each column occurs at most three times.",
    "progress_signal": "Compute the exact classical rank r separately in each sector. A nonzero (r+1)-minor at q=1 modulo 65537, after clearing denominators, certifies loss in that sector. Merely finding a tableau product that stops being harmonic does not."
  },
  {
    "idea": "Look for a local obstruction from a cycle of two-term equations in the column-alternating sector of G(m,4) with two sets. Take m=3,4, all column residues m−1, and balanced weights of total 4(m−1)+ms for s=4,5,6.",
    "why": "Alternation deletes a term whenever raising a target column duplicates another column. A surviving two-term equation fixes a ratio of source coefficients. A loop mixing derivative orders can return a different ratio at q=1 than at zero; this gives a potential certificate without computing a large generic rank.",
    "compute": "Index alternants by sorted quadruples of distinct exponent pairs. For each target B and feasible positive order d divisible in total by m, raise each B_j by d, discard collisions, and attach the sorting sign times 1+q|B_j|. Make every two-term row an edge. Use a spanning forest to compare exact signed ratio products around cycles at q=0 and q=1. For a cycle consistent only at zero, solve the full classical stack with one cycle coordinate fixed to 1.",
    "progress_signal": "The certificate is the explicit cycle with ratio product 1 at zero and unequal to 1 at one, together with the normalized classical vector. The cycle forces that coordinate to vanish formally, whereas the vector proves that imposing its vanishing cuts the classical kernel dimension by one. A cycle without that vector is not evidence of loss."
  }
]
