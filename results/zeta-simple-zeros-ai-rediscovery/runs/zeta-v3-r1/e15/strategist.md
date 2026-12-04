[
  {
    "idea": "Prove a boundary argument identity that distinguishes simple zeros from multiple zeros before estimating any zeta moment.",
    "why": "Let F(t)=ξ(1/2+it), a=19/40, b=21/(20 log T), and E=aF−ibF′. On the line this is the completed pencil aξ+bξ′. After division by the completion factor, its leading ζ coefficient is a+b(log T)/2=1, matching the affine moment in the log.",
    "compute": "Take endpoints U,V where F is nonzero and indent above each real zero in the complex t-plane. Put θ=−arctan(bF′/(aF)). Prove that the limiting argument change of E is θ(V)−θ(U)+πΣᵣ(2−mᵣ). Indeed, F′/F has principal part mᵣ/(t−r), giving a π contribution between adjacent intervals, while the clockwise indentation contributes −(mᵣ−1)π.",
    "progress_signal": "First compile the one-root formula for F=(t−r)^m g with g(r)≠0, then telescope over a finite interval. Since 2−m is 1 for a simple zero and nonpositive otherwise, this gives a finite-height lower bound for the simple count, not merely the distinct count."
  },
  {
    "idea": "Cancel the two diagonal poles separately for each mollifier pair, before summing or differentiating.",
    "why": "For g=gcd(h,k), u=k/g, v=h/g, z=α+β and L=log(t/(2π)), the paired principal parts with the leading dual factor have numerator u^(−α)v^(−β)−exp(−Lz)u^βv^α. Its cancellation does not require an Euler product or a bound near a zeta pole.",
    "compute": "Set ℓ=L−log(uv). For z≠0, prove that the numerator divided by z equals ∫₀^ℓ exp(−α(log u+r)−β(log v+r)) dr. Use the integral as the holomorphic extension at z=0, rather than evaluating Lean division there. For h,k≤T^0.499 and t≥T, certify ℓ≥0.002 log T−log(2π).",
    "progress_signal": "Compile the extended mixed affine derivative at α=β=0: applying (1+d∂α)(1+d∂β) gives exactly ∫₀^ℓ (1−d(log u+r))(1−d(log v+r)) dr. This isolates an explicit nonsingular diagonal contribution; the regular zeta terms and exact dual-factor error remain separate obligations."
  },
  {
    "idea": "Certify the actual approximate-functional-equation weights on two Mellin lines, using a beta integral and gamma recurrence instead of differentiated Stirling asymptotics.",
    "why": "This tests the unverified hypothesis behind the off-diagonal power saving: the twice-differentiated weight must stay polylogarithmic after multiplication by T², and the discarded mn tail must remain small after summation.",
    "compute": "Use the Gaussian cutoff exp(w²). For x=mn≤T^1.001 move to Re w=−1/log T: the residue is 1, x^(1/log T)≤exp(1.001), and the beta integral bounds the negative real gamma shift. For the tail use Re w=4000, so each gamma factor shifts by the integer 2000. First bound Σₙ((n+a)²+y²)⁻¹ for a≥1/8 by splitting at n=⌈|y|⌉. The digamma series then bounds imaginary gamma shifts and gives ψ′=O(1/T), ψ″=O(1/T²) when |y| is comparable to T.",
    "progress_signal": "The first Lean checkpoint is the uniform series bound, independent of zeta. The weight-level checks are Tʲ|∂ₜʲV(x,t)|≪log T for j=0,1,2 on the retained range and |V(x,t)|≪(T/x)^4000 on the tail, uniformly in the scaled shifts. Sum the latter over h,k,m,n to check an o(T) error rather than just pointwise decay."
  }
]
