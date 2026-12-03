[
  {
    "idea": "Test whether one additional hit destroys a classical harmonic in degree 21 for S₈ with one row, alternating separately in A={1,2,3,4} and B={5,6,7,8}.",
    "why": "This block has dimension 224 and classical nullity 7, the coefficient of t⁹ in the Gaussian binomial [8 choose 4]ₜ. Degree 21 is the first degree in this block where the second paper’s eight-factor truncation can miss a hit: the minimum degree is 12, and there is exactly one omitted ordered word, P_(q,1)⁹.",
    "compute": "Put v=Δ(A)Δ(B). Form the 217 hit columns P_(q,λ)(v s_μ(A)) for μ inside the 4-by-4 rectangle, |λ|+|μ|=9 and 1≤length(λ)≤8. Append P_(q,1)⁹v. Use pairs of four-variable alternants as coordinates: P_(q,k) raises one exponent a to a+k with weight 1+qa, then reorders with sign; repeated exponents vanish. Test the resulting 224-by-218 matrix at q=1,2 modulo 1009.",
    "progress_signal": "A specified nonzero 218-minor certifies a counterexample against exact classical rank 217. If the appended column is dependent over Q(q), that instead settles this block: there are no other omitted words in this degree."
  },
  {
    "idea": "Test four marks of symmetry type (2,2) in G(3,4), ordered residues (0,1,1,2), at multidegrees (3B,2,2) for B=3,4,5.",
    "why": "This isolates two antisymmetric pairs rather than four symmetric or alternating marks. At level zero the three residue values allow zero, one or two marks in a column. The question is whether classical cancellations between these different column contents survive the residual-degree weights, not whether the Plücker identity itself survives.",
    "compute": "Take the SL₂-invariant summand for the last two rows y,z. For c=r+3b with Σb=B, use basis elements x^(c−t)[ij][kl], where [ij]=y_i z_j−y_j z_i, t counts the four indices, t≤c, i<j, k<l, i≤k and j≤l. This gives at most 400, 700 and 1120 columns respectively. Expand each bracket product and stack all feasible positive deletion orders divisible by 3. In ordinary monomials use the falling-factorial derivative coefficient times 1+q(c_j−|e|) for deletion e from column j.",
    "progress_signal": "Compute the full classical rank R over Q, then seek a labeled (R+1)-minor nonzero at q=2 modulo 1009. The SL₂-invariant space is a direct symmetry summand, so a loss there cannot be compensated elsewhere. A failed lift of just one bracket product is not a certificate."
  },
  {
    "idea": "Test compatibility between two last-column coefficients in G(2,6), residues (0,0,0,0,0,1), alternating in the first five columns, at bidegrees (8,7), (9,8) and (10,9).",
    "why": "The distinguished odd column has two minimal exponents, (1,0) and (0,1), rather than the single tail in the one-row string construction. Both tails determine mixed higher coefficients. In particular, the coefficient at (3,2) must agree when reconstructed by a direct order-four deletion or by two order-two deletions.",
    "compute": "Expand in last-column divided powers with coefficients f_α, and let D′ act on the first five columns. Keep only the two tails. For each odd |α|≥3 choose a unit vector β≤α and substitute f_α=−D′_(q,α−β)f_β/(1+q). Impose every feasible recurrence D′_(q,e)f_α+(1+q|α|)f_(α+e)=0 for positive even |e|, including the equations from the unchosen tail. Clearing 1+q gives a matrix of degree at most two. Index each tail by five distinct even-total exponent pairs; at (8,7) there are at most 308 tail columns even before filtering by row sums.",
    "progress_signal": "Compare the complete reduced matrix’s exact rank R at zero with its rank at q=1 modulo 1009. A nonzero (R+1)-minor certifies formal loss: the eliminated coefficients are uniquely recoverable both at zero and at the test value. A discrepancy for a prescribed pair of tails alone does not count."
  }
]
