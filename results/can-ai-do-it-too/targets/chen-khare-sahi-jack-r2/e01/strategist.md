[
  {
    "idea": "Look immediately to the right of the Schur parameter: σ=1, n=d=4,…,8, starting with the cover (d) ≻ (d−1,1).",
    "why": "By (3.10) and the Schur Cauchy identity, the coefficient of a hook ρ=(d−r,1^r) in the one-row Jack is proportional to the hook-content evaluation s_ρ(1^τ). For τ just above 1 its sign alternates with r. The question is whether this motion crosses a face of the full semiring, not merely whether a Schur coefficient becomes negative.",
    "compute": "Write D(t) for the normalized target difference. Compute D′(1) from (2.8)–(2.10) at t=1+h modulo h². Enumerate degree-d products G of normalized Schurs and Schur cover differences containing at least one difference. These suffice: covers telescope, and pure products evaluate to 1 at 1_n while D evaluates to 0. Solve the rational constraints L(G)≥0, L(D(1))=0, L(D′(1))=−1. Reuse the product matrix for other covers of degree d.",
    "progress_signal": "A feasible L guarantees that τ=1+2^(−k) works for sufficiently large k. Return the first k with exactly verified L(D(τ))<0, together with L and its nonnegative product scores."
  },
  {
    "idea": "Test rectangle-splitting covers (a+1,a^(k−2),a−1) ≻ (a^k) at (σ,τ)=(1/2,1), with a∈{2,3}, k∈{3,4}, d=ak and n∈{d,2d}.",
    "why": "These covers move a box between nonadjacent rows. Ordinary first derivatives in x cannot distinguish the two normalized polynomials at 1_n, but derivatives in the independent elementary coordinates e_j can. They also eliminate every product containing two differences, making a higher-rank search cheap.",
    "compute": "Express the polynomials in elementary coordinates and take gradients at e_j=binom(n,j). For every normalized σ-Jack cover difference C of degree at most d, impose v·∇C≥0. For the normalized Schur target D impose v·∇D=−1. This tests the full zero-at-1 face: by the product rule a product with one difference has that difference’s gradient, and a product with two or more has zero gradient. Pure products cannot occur in a representation of D.",
    "progress_signal": "A rational v certifies the explicit rectangle, rank and parameter pair using only the table of cover-gradient scores. Infeasibility rules out this derivative test for that case, not a higher-order obstruction."
  },
  {
    "idea": "Search for a rational evaluation of the elementary generators that separates a Schur difference from the Muirhead semiring at (σ,τ)=(0,1), without requiring an underlying nonnegative spectrum.",
    "why": "A ring evaluation that is nonnegative on every source generator through degree d is automatically nonnegative on every degree-d product. Allowing formal elementary values tests more than evaluation on the positive orthant, where the Schur inequality is already known.",
    "compute": "Take n=d=6,…,10. Fix e_j for j≤floor(d/2) at their values on a vector with r entries equal to 4 and the rest 1, for r=1 and r=floor(n/2). Leave the higher e_j free. Every polynomial through degree d is jointly affine in those free coordinates by weighted degree. Impose nonnegativity of all normalized monomials and all Muirhead cover differences through degree d, then minimize each normalized Schur cover difference by rational linear programming. Start with (d−2,2) ≻ (d−2,1,1), the shape family of Example 4.1 but in a different rank.",
    "progress_signal": "A rational elementary tuple with negative target value is the certificate: report the tuple, the exact target value and the minimum source-generator value. No product enumeration or inference from failure of Jack-cone membership is needed."
  }
]
