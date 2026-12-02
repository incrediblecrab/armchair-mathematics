[
  {
    "idea": "Retest the 24 hyperbolic and 368 affine Ã₃ exceptional pairs with K = D_R(x) ∩ D_R(w).",
    "why": "This is the cheapest unresolved test: the log already gives zero defect at x and positive defect above it. Only neighbor eligibility changes. The evidence favors the assertion for the tested parabolics, but does not settle a strictly larger K.",
    "compute": "Skip K = J. Filter the existing list of defective upward neighbors y by K ⊆ D_R(y). Discard a pair immediately if a defective simple-left ascent y = sᵢx is present: a reduced word for x ending in any j ∈ D_R(x) extends on the left to one for y, so every such j survives.",
    "progress_signal": "No defective neighbor survives the filter. Output x, z, w, K, the known d_w(z) > ℓ(w), and every actual upward reflection neighbor in M_K with its degree. An empty defective list certifies failure only if the underlying neighbor list includes noncovers."
  },
  {
    "idea": "Test the explicit E₆ prefix that makes the old detector ineligible.",
    "why": "This costs one 36-reflection test before any family search. With v = 13, b = 13254363243, c = 1254363243 and p = 2312634, put A = pv, B = pb, C = pc. The old edge survives, but Aα₅ and Bα₅ are positive while Cα₅ = −α₂. Thus the detector fails a required descent after opposition. The new opposition top has length 9, outside the exhausted range.",
    "compute": "Let Ω be the E₆ longest element, x = ΩB, w = ΩA, and K = D_R(x) ∩ D_R(w). For A ≤ r ≤ B compute Q(r) = ℓ(A) − #{t ∈ T : A ≰ tr}, which equals q_w(Ωr). Test r = B and C first; if needed scan the interval. Then try other common prefixes preserving A ≤ C < B and the node-5 sign split, skipping previously tested tops.",
    "progress_signal": "Q(B) = 0 and some explicit r has Q(r) > 0. Certify failure if Q(d) = 0 for every d = tB with A ≤ d < B and K ⊆ D_R(Ωd). The sign split alone does not establish that C is still defective."
  },
  {
    "idea": "Reuse the rank-three ideals for untested starts, then extend with a folded word pattern.",
    "why": "The affine C̃₂/G̃₂ exclusions concern base starts, and the hyperbolic exclusion used one parabolic. Reusing an ideal for all starts is cheaper than increasing its length bound. The folded pattern then targets the specific obstruction that coset maximization can destroy adjacency.",
    "compute": "On the logged rank-three tops, test unexamined starts with K = D_R(x) ∩ D_R(w). For a bounded extension take m_ac = 2, m_ab = 4, m_bc ∈ {4,6,∞}, ℓ(p) ≤ 5, and length-additive x = pb, u = pba, z = pbab. Test full-support tops of length ≤ 18 with z ≤ w and b ∈ D_R(w). Compute intrinsic degrees by deleting each position of one reduced word of every vertex of I_w and recording the resulting undirected edges, including nonreduced deletion products.",
    "progress_signal": "In the patterned family, d_w(u) = d_w(z) by right b-stability, but z is not adjacent to x because their lengths differ by two. Seek d_w(x) = ℓ(w) < d_w(z), then list every actual upward neighbor in M_K and require degree ℓ(w) at each."
  },
  {
    "idea": "Make short common right cuts at the E₆ near miss and the E₈ calibration pair.",
    "why": "These are small, finite tests with exact edge-loss targets. Unlike merely shrinking J, cutting the top can separate the degrees of the old detector and its right translate.",
    "compute": "In E₆ use (X,Y,U) = Ω·(13254363243,1254363243,13), J = {2,4,5,6}, k = 3. In E₈ use J = S ∖ {7}, X = w₀(J), Y = s₇X, U = s₇Ω, k = 1. For each h ∈ W_J of length k put x = Xh, w = Uh, K = D_R(x) ∩ D_R(w). For p ≤ w count R(p) = #{t : tp ≤ U, tp ≰ w} over all 36 or 120 reflections. Then q_w(p) = q_U(p) + k − R(p).",
    "progress_signal": "Keep Y ≤ w, R(x) = k and R(Y) ≤ k. This makes Y a positive-defect witness that cannot itself be adjacent to x: their length difference is k + 1, which is even. Check every eligible upward endpoint, including Yh if eligible, for degree ℓ(w)."
  },
  {
    "idea": "Extend the affine Ã₃ near miss to tops with both 0 and 2 as left descents.",
    "why": "This neutralizes the known detector exactly rather than hoping its degree drops. Left multiplication by s₂ preserves the new ideal and its reflection graph, so the former rescue s₂x has the same degree as x.",
    "compute": "Fix x = (2,1,4,3), u = (−1,1,4,6), and U = (6,5,7,−8). Enumerate v ≥ U of lengths 15–20 with {0,2} ⊆ D_L(v) and {1,3} ⊆ D_R(v). Put h = ℓ(v) − 13 and G(p) = #{t : tp ≤ v, tp ≰ U}. Keep G(x) = h and G(u) ≥ h, using the logged degrees 13 and 14.",
    "progress_signal": "A surviving top has zero defect at x and positive defect at u, while neither s₀x nor s₂x can rescue it. List the degrees of all actual upward reflection neighbors of x with right descents 1 and 3; all must equal ℓ(v)."
  },
  {
    "idea": "Cut the affine C̃₃ spherical rise to nonspherical right-maximal tops, allowing all orientations of the start and witness.",
    "why": "One projected ideal covers the duplicate rotation and trimming proposals. The known degrees 37 and 39 give exact pruning thresholds before any neighbor scan. Prioritize x,z with zx⁻¹ a nonidentity translation, so the intended witness cannot itself rescue x.",
    "compute": "Let J be the finite nodes, U the spherical maximum for (2,2,0), and m(η) = max(t_ηW_J). Take x = m(η), z = m(ξ) for signed permutations of (1,0,0), (1,1,0). Enumerate x ≤ z ≤ v < U with J ⊆ D_R(v) but J ⊈ D_L(v), starting with tops in the (2,2,0) orbit. Form Ω_v = {a(0) : a ≤ v} by projected subwords. At any site the full degree is 9 plus the number of other Ω_v sites on its nine coroot lines.",
    "progress_signal": "For h = 29 − ℓ(v), exactly h + 8 line points must disappear at η and at most h + 9 at ξ. For each remaining aligned site at η, form its actual affine reflection t. Require degree ℓ(v) at every tx > x in M_J; do not replace tx by its coset maximum."
  },
  {
    "idea": "Cut the tight E₈ adjoint fibers and test both the direct and inverse parabolics from one degree table.",
    "why": "The uncut inverse seed already has a replacement detector, s_σA, so inversion alone is not a new candidate there. A proper top cut changes degrees. Inversion then supplies a second eligibility test without a second Bruhat-graph computation.",
    "compute": "Put P = S ∖ {7}, σ = α₂+α₃+α₄+α₈, A = m(σ+α₃), C = m(σ), B = m(−σ), where m(ρ) is the P-maximum sending the highest root to ρ. Test a = Ag ≤ u = Bh with 1 ≤ ℓ(h) ≤ 4, first g = e,h, then ℓ(g) ≤ 2. Broaden to the 56-by-56 pairs of finer maxima in AW_P and BW_P for P ∖ {6}, keeping u < B. Compute d_u(p) = #{t ∈ T : Ωu ≤ Ωtp} over all 120 reflections. Test comparable lifts of C first for a witness.",
    "progress_signal": "Find d_u(a) = ℓ(u) < d_u(z) for a ≤ z ≤ u. List all a < ta ≤ u once. For the direct test retain endpoints containing D_R(a) ∩ D_R(u) in their right descents; for the inverse test use the analogous left descents. Either filtered list consisting entirely of degree-ℓ(u) endpoints certifies its respective pair."
  },
  {
    "idea": "Insert a fixed residue in affine Ã₄ so the former rescuing cover becomes a noncover reflection edge.",
    "why": "One length-19 ideal suffices. The construction keeps an explicit hidden endpoint while separating the old rescue from the covers, making it a targeted test of the full reflection-neighbor condition.",
    "compute": "Take J = {1,4}, x = (2,1,3,5,4), U = (7,6,3,9,−10), h = xs₀ = (−1,1,3,5,7), and y = (4,1,3,5,2). Build the complete reflection graph of I_U by single deletions. Enumerate right J-maximal w with hs₁s₄ ≤ w ≤ U and restrict the graph to I_w, not to [x,w].",
    "progress_signal": "Keep d_w(x) = ℓ(w) < d_w(h), with y absent or of degree ℓ(w). The length-five y is adjacent to the length-two x, so a cover scan would miss it. Certify only after listing all eligible upward endpoints and their degrees."
  },
  {
    "idea": "Test rank-four braid deformations that preserve the hidden endpoint or duplicate the hyperbolic middle node.",
    "why": "These bounded word families are exact but lower priority: unlike the cuts above, they do not inherit degree data. Start with the 27 duplicated-node tops, which have a known control, before varying longer square words.",
    "compute": "Set m₀₂ = m₁₃ = 2 and J = {1,3}. First use m₀₁ = m₀₃ = 4, m₁₂ = m₂₃ = 6, x = 013, and w = A0B2C013 for A,B,C ∈ {1,3,13}. Next keep m₀₁ = m₀₃ = 3 and set m₁₂ = m₂₃ ∈ {4,6}; take x = 13, u = x0, and reduced tops (01·2^ε₁·3)⋯(01·2^εₖ·3)1 for 2 ≤ k ≤ 5 and εᵢ ∈ {0,1}. Compute each intrinsic ideal and its full deletion graph.",
    "progress_signal": "The duplicated-node control A = B = C = 1 should give degrees 8 at 013 and 9 at 0213, not a counterexample. In the side deformations test u first as witness. A hit needs explicit x ≤ z ≤ w of degrees ℓ(w), greater than ℓ(w), respectively, and degree ℓ(w) at every actual eligible upward neighbor."
  }
]
