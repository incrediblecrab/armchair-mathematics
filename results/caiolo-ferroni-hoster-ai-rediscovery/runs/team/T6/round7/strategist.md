[
  {
    "id": "H1",
    "idea": "Split the best rank-six quadratic construction into two ternary blocks. In PG(5,3), write a point as [u:v], set A=sum(u_i²) and Q=A+sum(v_i²), and retain it when (A,Q) belongs to a mask T in F₃².",
    "why": "The one-form construction cannot exceed 4ac/b²=4/5. A joint mask can keep some points and discard others at the same Q-value, changing which subspaces they span. The one-form bound therefore does not settle this family.",
    "compute": "Test all 512 masks, skipping restrictions of rank below six. Enumerate the 56,632 ambient vector subspaces once, grouping them under signed coordinate permutations within each block. For each upper-orbit representative count its subspaces by lower orbit. For each mask keep an orbit only if its representative is spanned by the retained points it contains. Use these incidences in Propositions 4.6–4.7 to compute Γ=a+bt+ct² exactly.",
    "progress_signal": "Report the exact maximum of 4ac/b² and an attaining mask. A value above 4/5 beats the entire one-form family; only a value above 1 refutes the conjecture. For such a mask, rebuild the flats without orbit compression and give H*=a(1+x)^5+bx(1+x)^3+cx²(1+x) and the negative integer b²−4ac."
  },
  {
    "id": "H2",
    "idea": "Test a rank-eight expansion of the Vámos polymatroid, not a series extension. Use blocks A,B,C,D of sizes m,m,n,n with m,n≥4. Define f on block subsets by f(∅)=0, f(singleton)=2, f(pair)=3 except f(CD)=4, and f=4 on larger sets. For block counts s, take r(s)=min_J(2f(J)+sum_{i outside J}s_i), the natural matroid rank of the integral polymatroid 2f.",
    "why": "Five overlapping block pairs have rank six inside a rank-eight matroid. Varying m and n separately changes the flag counts through the blocks incident to three deficient pairs versus those incident to two. The Γ-polynomial is now at most cubic, so the rank-six quadratic test does not constrain a collision.",
    "compute": "A flat contains either its whole block or at most three elements of it. Enumerate these count types, test flatness by single-element rank increments, and count lower types s inside upper types u with product_i binom(u_i,s_i). Compute Γ on the 7-by-7 grid m,n=4,…,10 and interpolate. This is exact: along a flag, each block passes from full to partial at most once going downward, choosing at most three elements, so each Γ coefficient has degree at most six in each parameter. Test the shifted cubic discriminant and leading coefficient for coefficientwise positivity at m=4+u,n=4+v. If inconclusive, isolate their real zeros in m on the slices n=4,5,8,16,64 and test integer parameters in the resulting intervals and at integer endpoints.",
    "progress_signal": "An integer pair with genuine cubic Γ and negative discriminant gives a witness: recompute its exact H* directly from the flats and report both polynomials and the discriminant. Conversely, strict positivity of the leading coefficient and discriminant on the shifted quadrant would exclude the entire two-parameter family; a certified slice excludes infinitely many matroids."
  },
  {
    "id": "H3",
    "idea": "Exhaust the binary lifts of K₆ obtained by appending two independent gain rows to its reduced vertex-edge incidence matrix. This changes dependencies among the existing 15 edges rather than adding an element on split hyperplanes.",
    "why": "An edge set gains rank equal to the dimension of the span of its cycle gains in F₂². Thus two vertex-disjoint unbalanced cycles gain one rank together if their gains agree, but two if they differ. This couples flags in disconnected subgraphs even when the underlying graph and edge counts are unchanged.",
    "compute": "Use row operations to zero both gain rows on the star at vertex 1. Enumerate the 174,251 two-dimensional row spaces on the ten remaining chords, quotienting by vertex permutations and restoring the star normalization. Each representative gives a rank-seven matroid. Tabulate binary ranks on its 2^15 edge subsets and extract the flats. Compute Γ by counting maximal chains by their number of ascents in the minimum-edge labeling, rejecting consecutive ascents and a final ascent as in Theorem 4.9.",
    "progress_signal": "For a failure, publish the two ten-bit rows in lexicographic chord order, the exact H*, and a negative cubic discriminant or a square-free Sturm count proving nonreal roots. Otherwise, exact root counts for every orbit exclude this whole lift family. Such an exclusion would strengthen the existing evidence favoring the conjecture, not prove it."
  }
]
