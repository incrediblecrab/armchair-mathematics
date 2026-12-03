[
  {
    "idea": "Test whether half-integral root-string endpoints hide a positive orbit in the spherical affine C4 Grassmannian.",
    "why": "The sum of continuous chord lengths in a signed-permutation polytope is concave and Weyl-invariant, so it cannot increase up the dominance order. The lattice count can increase: diagonal chords can have half-integral endpoints. In rank four, a rounding change can involve three coordinates, while one reflection changes at most two.",
    "compute": "Take every partition 6 ≥ λ₁ ≥ λ₂ ≥ λ₃ ≥ λ₄ ≥ 0. Write w_μ = max(W₀t_μW₀). Enumerate integer points η whose sorted absolute coordinates have partial sums bounded by those of λ. Let D(η) count all other such points on lines through η parallel to eᵢ or eᵢ ± eⱼ. At the maximal lift of η the full degree is D(η)+16; the top length is L+16, where L=8λ₁+6λ₂+4λ₃+2λ₄. For each μ with D(μ)=L and some dominating ν with D(ν)>L, enumerate every line neighbor of w_μ(0), retaining upward cosets by maximal-lift length.",
    "progress_signal": "Count zero-to-positive orbit pairs, then count positive upward cosets at each source. A count of zero in the second test certifies the pair x=w_μ, z=w_ν, w=w_λ; a dominance rise alone does not."
  },
  {
    "idea": "Look for positives separated from x by finite quotient images in the triangle (m_ab,m_bc,m_ac)=(4,6,∞), with J empty.",
    "why": "Making c central gives a quotient I₂(4) × A₁; making a central gives A₁ × I₂(6). Every reflection maps to a reflection in both. Thus even an odd-rank positive z cannot detect x if zx⁻¹ has nonidentity components in both factors of either quotient. This obstruction applies to rank-skipping edges as well as covers.",
    "compute": "Take length-additive tops consisting of four alternating blocks on ab, bc, ab, bc, each of length 2 through its braid length, with total length at most 14. Deduplicate tops. Build each full interval by subwords and its downward edges by single deletions from one reduced word per vertex, retaining nonreduced deletion products. For every zero x below a positive, count the positives z ≥ x for which zx⁻¹ maps to a reflection in both quotients.",
    "progress_signal": "Zero quotient-compatible positives is sufficient for failure. If even one is compatible, test actual adjacency rather than discarding x: compatibility is only necessary. For a survivor, record reduced words for x,z,w and the full degrees at x,z and every upward neighbor of x."
  },
  {
    "idea": "Test whether one right ascent erases every positive detector of x but preserves a more distant positive in the compact triangle (m_ab,m_bc,m_ac)=(3,4,4), with J empty.",
    "why": "For w=vs with ℓ(w)=ℓ(v)+1, the new vertices are B=(I_v s) minus I_v. At an old vertex u the exact update is q_w(u)=q_v(u)+A(u)−1, where A(u) counts reflection neighbors in B. An old defect-one detector disappears exactly when A(u)=0; an old zero stays zero exactly when A(u)=1. This gives a targeted test for losing the last detector.",
    "compute": "Scan full-support v through length 12 and all right ascents s. Keep old zeros x with at least one positive upward neighbor, all such neighbors having defect one. Compute B once per ascent. Require A(x)=1 and A(y)=0 at every old positive detector y. Then compute the entire upward neighborhood in I_w, including old vertices that newly became positive, and test whether any positive z remains above x.",
    "progress_signal": "Distinguish erasing all old detectors from erasing all detectors: report how often a positive survives above x and how many replacement detectors are covers versus longer edges. Only zero replacements with a surviving positive warrants a reduced-word and exact-degree certificate."
  }
]
