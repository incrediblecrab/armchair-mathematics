[
  {
    "idea": "Search every affine C₂ Grassmannian top of quotient length at most 36, including nonspherical tops.",
    "why": "The corrected statement is true in finite Weyl groups: by Lemma 6.1, q_w is constant on each right coset, so the positive neighbor supplied by Corollary 1.3 stays positive upon taking its coset maximum. Corollary 1.4 likewise excludes every affine A quotient. Affine C₂ is not excluded, and its quotient admits an exact four-line test.",
    "compute": "Identify cosets with lattice points via g ↦ g(0,0), using s₀(i,j)=(1−i,j), s₁(i,j)=(j,i), s₂(i,j)=(i,−j), and J={s₁,s₂}. BFS gives a shortest word u for each top. Apply its subwords to the origin by right-to-left set propagation to get the exact quotient ideal Dᵤ. At p, sum the occupancies in Dᵤ of its row, column and two diagonals, then subtract 4+ℓ(u). This is q_w at the maximal lift for w=u·w₀(J): every other lattice point on those lines is a reflection neighbor.",
    "progress_signal": "For each zero-defect p below a positive z, count positive upward neighbors on its four lines; test p≤z by membership in D_z. A count of zero certifies a witness. Save u, p, z and the upward line-neighbor defect list; otherwise report the quotient-length bound exhausted."
  },
  {
    "idea": "Test the compact hyperbolic triangle (m_ab,m_bc,m_ac)=(4,6,2), with J={a,c}, for a defect first visible two edges above x.",
    "why": "Two edges suffice as a search target: choose a Bruhat-maximal failing coset x. Its first cover y toward a positive vertex must have defect zero, but y cannot also fail, so y has a positive upward neighbor. The B₂ and G₂ braid relations sharing b give a small rank-three setting in which to test this pattern.",
    "compute": "Enumerate tops w of length at most 16 by integral simple-root matrices. Require wa<w, wc<w and both (ab)² and (bc)³ below w, so both finite dihedral longest elements occur. Build I_w by subwords. For every v in I_w, delete each letter of one reduced word for v, retaining even nonreduced products: these are exactly its downward reflection neighbors. Accumulate full degrees, subtract ℓ(w), and project edges to coset maxima, dropping loops.",
    "progress_signal": "Search backward from positive z along x→y→z with q_w(x)=q_w(y)=0. Accept only if the entire upward coset-neighbor list of x has defect zero. Record reduced words for x,y,z,w and that list; a degree rise on y→z alone is not a hit."
  },
  {
    "idea": "Test long alternating words interrupted twice in the cusped triangle (m_ab,m_bc,m_ac)=(∞,3,2), with J={c}.",
    "why": "Unlike the compact triangle, ⟨a,b⟩ is infinite dihedral. Two occurrences of c move the word between conjugate dihedral subgroups, testing whether a degree increase from a long dihedral slice can occur beyond the first neighborhood. This family also admits an independent matrix test for every coset edge.",
    "compute": "Take w=max(gW_J) for g=(ab)^p c h c (ab)^r, with h=(ab)^q or (ba)^q, 1≤p,q≤4 and 1≤r≤2. Realize a,b,c in PGL₂(Z) as t↦−t, 1−t, 1/t. Use reduced words and subwords to enumerate the quotient ideal. Distinct maximal lifts u,v are neighbors exactly when vu⁻¹ or vcu⁻¹ has determinant −1 and trace zero: such an involution is a mirror reflection of the triangle tiling. Subtract ℓ(w)−1 from each quotient degree.",
    "progress_signal": "Return parameters and maximal lifts x,z only if x≤z, q_w(x)=0<q_w(z), and every longer matrix-tested neighbor of x has defect zero. Retain the full neighbor list with degrees, including edges detected only by vcu⁻¹; omitting those would repeat the F₄ false positive."
  }
]
