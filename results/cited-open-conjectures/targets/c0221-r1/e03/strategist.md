[
  {
    "idea": "Test whether mixed column parity breaks lifting for G(2,4) with two sets, ordered parities (1,1,0,0), and bidegree (5,5).",
    "why": "A diagonal rescaling of divided powers removes every order-2 deformation factor. After that rescaling, an order-4 lowering to column B_j has coefficient 1/(1+q(|B_j|+2)). Odd and even columns therefore contribute different weights to the same relation. The all-even tests do not probe that interaction.",
    "compute": "Split the block by the four sign choices for swaps (12) and (34). In each signed orbit basis, stack all feasible orders 2, 4, 6, 8 using the original coefficient 1+q|B_j|; order 10 is zero by parity. Compute each classical rank r over Q, then screen q=1 and 2 modulo 65537.",
    "progress_signal": "Save the orbit labels, signed basis convention, and determinant of any nonzero (r+1)-minor. That certifies formal loss. If sampled ranks only tie, the block remains open; an exact lift in all four sectors would settle every bidegree of total 10 in this residue block."
  },
  {
    "idea": "Test a genuinely diagonal classical harmonic in the non-sign S6 representation (3,3), first at bidegree (7,1), then at (4,4).",
    "why": "The one-set fake degrees of (3,3) are 3, 5, 6, 7, 9. For a classical vector f on the degree-9 line, the second polarization Σ_j y_j ∂²_{x_j}f is classical and nonzero: degree 9 rules out a multiaffine f in six variables. There is no degree-8 one-set vector of this type to polarize instead. This gives a specific classical multiplicity whose lift is not explained by one-set equality.",
    "compute": "Use orbit sums symmetric within each triple 123 and 456 and odd under exchange of the triples. This selects one multiplicity space each for (5,1) and (3,3). With J the sum of all 15 transpositions, P=9I−J kills (5,1) and acts by 6 on (3,3). Stack all applicable positive orders into A(q) and compare ranks of A(q)P, first over Q at zero and then modulo 65537 at q=1.",
    "progress_signal": "A modular minor larger than the exact classical rank certifies loss specifically in (3,3), whether or not the displayed polarization itself lifts. Exact equality at (4,4) would rule out loss throughout this two-set type at total degree 8."
  },
  {
    "idea": "Look for a loss confined to a four-row GL type: S7 column sign, four sets, highest weight (a,1,1,1) for a=10,11,12.",
    "why": "These types cannot occur in any three-set calculation. Alternating the three singleton rows encodes them as three exterior marks on distinct columns. Swapping two marked columns contributes an exterior sign, so their x-exponents may coincide even in column sign; unmarked exponents must be distinct. This gives a new collision pattern and a small exact test.",
    "compute": "Use sign-orbit representatives with three weakly increasing marked exponents and four strictly increasing unmarked exponents summing to a (only 54 representatives at a=12). Restrict to ker(Σ_j x_j ι_j), where ι_j removes mark j with exterior sign; this selects the four-row highest weight. Stack pure x-lowerings of orders 1 through a and one-mark contractions with 0 through a x-lowerings. For residual x-exponent b_j the coefficients are respectively 1+q(b_j+1_{j marked}) and 1+qb_j. Two-mark lowerings vanish. Compare ranks over Q at zero and over Q(q) directly.",
    "progress_signal": "A strict rank increase gives a certificate in a four-row multiplicity invisible to the logged balanced-weight tests. Extract a nonzero polynomial minor one larger than the classical rank; if the exact ranks tie, that particular highest weight is settled."
  }
]
