[
  {
    "idea": "Test a collision of two excluded reflections in finite E₈. In Figure 2 numbering, take v=s₁s₇, w=w₀v and J=S∖{s₁,s₇}. This top is outside the E₈/E₇ search.",
    "why": "The two generators commute, so v≤g exactly when both occur in the support of g. Put a=w₀x and Bᵢ(a)={r∈T : ra fixes the fundamental weight ωᵢ}. Order reversal gives d_w(x)=120−|B₁(a)∪B₇(a)| and ℓ(w)=118. For a≥v, each Bᵢ is empty or a singleton. Two distinct blockers give zero defect; if they coincide at b≤a, then z=w₀b has defect one even though neither one-node constraint detects a rise by itself.",
    "compute": "Enumerate the 30,240 minimal representatives a via the orbit of (ω₁,ω₇), whose stabilizer is W(D₆). Use the 120 root reflections to tabulate blockers and reflected products. Search for v≤b≤a with coincident blockers at b and distinct blockers at a. Test every v≤ra<a for which ra itself is right-J-minimal, not merely its coset projection.",
    "progress_signal": "Among pairs with a collision witness b, count positive eligible neighbors, including those where a blocker disappears rather than collides. A zero count gives a certificate with d_w(x)=118, d_w(z)=119 and degree 118 at every eligible neighbor."
  },
  {
    "idea": "Search the non-special vertex quotient of affine C₂ for a positive diagonal reflection whose target coset survives but whose reflected representative loses a required descent.",
    "why": "Use the simple reflections a(u,v)=(2−u,v), b(u,v)=(v,u), c(u,v)=(u,−v), and J={a,c}. Right cosets are indexed by the orbit of p=(1,0). Axis reflections preserve which coordinate is odd; diagonal reflections exchange it. This separates two possible sources of positive neighbors without discarding either.",
    "compute": "For every w∈M_J of length at most 32, form P_w={hp:h≤w} by subwords. At μ=xp the full degree is 2 plus the number of other points of P_w reachable by reflection in u=k, v=k or u±v=2k, k integral: exactly two mirrors fix μ, and each other target determines its mirror uniquely. At every zero-defect maximum x, test each reflected element tx for upward orientation and both right descents.",
    "progress_signal": "Find x with positive upward diagonal neighbors but none retaining J. Count the positive eligible axis neighbors separately: zero gives a counterexample, with any lost positive diagonal neighbor serving as z. Record the mirror and full degree of every eligible neighbor."
  },
  {
    "idea": "Test a singleton-descent parity obstruction in the compact hyperbolic crystallographic triangle m_ab=3, m_ac=m_bc=4, with J={c}.",
    "why": "For an upward reflection neighbor y of x, the maximum of yW_J is either y or yc. Its length gap from x is odd in the first case and even in the second. Thus positive adjacent cosets can exist while none supplies an eligible neighbor if all their maxima have even gap. This rank-three group is outside the finite and affine-A results.",
    "compute": "Use the integral Cartan matrix [[2,-1,-1],[-1,2,-1],[-2,-2,2]]. Enumerate tops through length 16 with wc<w and both acac and bcbc below w. In each subword interval, delete each letter of one reduced word for every vertex, evaluating even nonreduced deletions. These are all downward reflection neighbors; reverse the edges to obtain upward lists and tally full degrees. Test zero-defect x with D_R(x)∩D_R(w)={c}.",
    "progress_signal": "Among x with at least one positive upward neighbor in an even-gap coset, histogram the number in odd-gap cosets. A zero bin is decisive: take z=yc from an even-gap coset, where q_w(z)=q_w(y)>0 by coset invariance, and output reduced words and full degrees for x, z and every eligible neighbor."
  }
]
