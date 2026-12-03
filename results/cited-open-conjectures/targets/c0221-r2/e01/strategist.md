[
  {
    "idea": "Test whether unequal column residues destroy the top harmonic line for G(7,4) with one row. Use residues r=(0,1,3,6) and ordinary degrees 45 and 52.",
    "why": "At q=0, dividing out the residues in the divided-power basis gives the ordinary S4 harmonic problem. At formal q, the four residues give different Euler offsets, so the paper's common rescaling of q does not identify this block with the S4 block.",
    "compute": "Index divided-power monomials by exponent vectors r+7b with |b|=K, for K=5,6 respectively. For s=1,2, map b to each b−s e_j with coefficient 1+q(r_j+7(b_j−s)) when b_j≥s. Stack the two maps. The classical nullities are 3 and 1 from the S4 coinvariant Hilbert series, using all classical orders s=1,...,4. The matrices have only 56 and 84 columns, so test q=1 first, then compute exact polynomial rank if needed.",
    "progress_signal": "A nonzero minor of order 54 at K=5 or 84 at K=6 certifies formal loss. Its row and column indices and its nonzero residue at q=1 modulo a stated prime suffice. Conversely, polynomial ranks 53 and 83 rule out both candidates."
  },
  {
    "idea": "Look for a missing genuinely three-row alternating constituent for S6 with ℓ=3, at highest weights (k,2,1) and (k,3,1), 4≤k≤8.",
    "why": "These highest weights cannot come from polarizing two-row harmonics. Alternating determinants make the search small and expose the possible failure directly: two lowerings that cancel classically can acquire different Euler factors when their exponent vectors have different total degrees.",
    "compute": "At weight λ enumerate sorted sets A of six distinct triples summing to λ. Use the basis det[x_j^a/a!] with rows a in A. For each d, replace each eligible a by a−d with coefficient 1+q(|a|−|d|), discard repeated triples, and re-sort with sign. Stack orders 1,2 at q=1 and orders 1 through 6 at q=0. Append the two row-raising maps R_i=Σ_j x_ij ∂_(i+1,j), i=1,2, to both stacks to isolate highest weights.",
    "progress_signal": "Flag a weight whose highest-weight nullity drops. There, remove the raising maps and record the exact classical alternating rank r and a nonzero (r+1)-minor at q=1. This last check certifies a formal loss of sign multiplicity in the stated multidegree without relying on a highest-weight interpretation."
  },
  {
    "idea": "Search for a classical relation among hits that fails to lift for G(2,4) with ℓ=2. Use the all-even column-total sector in bidegrees (5,3), (4,4), (6,4), and (5,5).",
    "why": "This removes unequal residue offsets while retaining the mixed polarization xy. Each even column algebra has the relation (xy)²=x²y². Relations involving hits of different orders are a place where the Euler correction could produce a new independent hit, and a failed lift can give a shorter certificate than a large determinant.",
    "compute": "In each bidegree β form the hit map H(q)h=Σ_d P_(q,d)h_d=H0 h+q H1 h over all d≤β of positive even order, with h_d in the all-even sector of degree β−d. Here H1 h=Σ_(d,j) x_j^d E_j h_d, with E_j the column Euler operator. For a basis of ker H0, test v=H1 h0 modulo im H0. If every remainder vanishes, solve H0 h1=−H1 h0 and test v=H1 h1 instead.",
    "progress_signal": "Return h0 (and h1 if needed) and a rational functional L with L H0=0 and L(v)=1. Then qv=H(q)h0 or q²v=H(q)(h0+q h1). Thus v is a formal hit independent of lifts of a classical image basis, proving a strict rank increase and hence a harmonic dimension loss."
  }
]
