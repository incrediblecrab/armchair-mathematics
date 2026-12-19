[
  {
    "idea": "Test whether one repeated label among singletons makes adjacent ee slices incompatible. Use multiplicity words (1^a, r, 1^(2s+1)), where 1^k means k consecutive singleton labels, a ∈ {15,23,31}, r ∈ {3,7,11,15}, and s ∈ {0,1,2}.",
    "why": "The last singleton mixes two adjacent slices. Even if both slices before insertion are real-rooted, that does not guarantee their prescribed combination is real-rooted. This isolates what one repeated label can change relative to the proved distinct-label case.",
    "compute": "Remove the last singleton, let 2m be the remaining size, and compute its slices F_i by block insertion. For 1 ≤ i ≤ m−8 the actual final slice is G_i=(2i+1)F_i+2((m−i+1)F_{i−1}+(1−t)F'_{i−1}), by the singleton derivative D. Test these exact G_i, not arbitrary linear combinations.",
    "progress_signal": "A lack of common interlacing is only a lead. For a counterexample, give the word, i, the coefficients of G_i, and both whole-line Sturm variations for H=G_i/gcd(G_i,G_i'), with their difference strictly less than deg H."
  },
  {
    "idea": "Look for an order-induced failure near the low-ee edge: concatenate ten independently chosen pairs (2,5) or (5,2), and test i=1,2 in all 1,024 words.",
    "why": "Every word has the same block inventory and total size 70. Reversing pairs changes the order of insertion without changing the slice degree. A failure visible in the first seven coefficients can be certified without first constructing every degree-33 or degree-34 slice.",
    "compute": "Write S(t)=Σ c_j t^j and d=35−i. Cache shared prefixes and discard states whose x- and y-exponents sum to more than 2(i+6)+1: this sum increases by 2h_z at each transition, so c_0 through c_6 remain exact. Sturm-test J(u)=Σ_{j=0}^6 binom(d−j,6−j)c_j u^(6−j). This is the (d−6)th derivative of u^d S(1/u), divided by (d−6)!.",
    "progress_signal": "A nonreal zero of J forces a nonreal zero of S by Rolle's theorem. On a hit, regenerate the full slice and report its coefficients and square-free Sturm deficit. If every J passes, that excludes only this seven-coefficient obstruction."
  },
  {
    "idea": "Move a cut between two large internal labels while keeping total size fixed. Test (5, 2b, 2(L−b), 3) at i=L−4 for L ∈ {128,512,2048} and every integer 1 ≤ b < L.",
    "why": "These are all octic slices. Moving the cut transfers multiplicity from one label to its neighbor rather than refining a word or following a fixed ratio. Two root pairs could collide in a narrow interval of cut positions that tests at balanced and extreme positions would both miss.",
    "compute": "Retain only states whose y- and z-exponents sum to at most 16. For 9 ≤ b ≤ L−9 each octic coefficient is polynomial in b of degree at most 40: the x-column degrees contribute at most Σh_x=8, and the y,z columns contribute at most 16 for each varying block. Thus 41 exact determinant evaluations per L suffice for interpolation. Evaluate every interior integer by forward differences, compute the boundary positions directly, and Sturm-test the degree-at-most-four g in S(t)=(1+t)^8 g(t/(1+t)^2).",
    "progress_signal": "A Sturm deficit for g identifies an integer cut to recompute directly; report b, the octic coefficients, and the octic's square-free Sturm deficit. If none fail, all 2,685 specified cuts are excluded, adding finite evidence for real-rootedness without extrapolation."
  }
]
