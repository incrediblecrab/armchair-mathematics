[
  {
    "idea": "Test large-k interior degrees for λ=(2r+1,5,3,3), μ=(2r−2,4,4,2,2,2), r=3,4,5. These pairs have a parity obstruction absent from the logged edge searches.",
    "why": "Every part of μ is even and every row of λ is odd, so the parts of μ cannot be grouped into the row sizes of λ. At t=1 the transformed integral form factors row by row as ∏ᵢ(q;q)_{λᵢ}h_{λᵢ}[X/(1−q)], while Q′μ(1)=hμ. The grouping obstruction therefore forces the log's reduced numerator R(q,1) to vanish. This cancels the highest power of k in every interior-gap coefficient; the sign is decided by lower orders.",
    "compute": "Compute R on each dominance interval. Set m=|λ|−6 and B=degₜR. For x=i+1/4,i+1/2,i+3/4 with 0<x<deg_q R, form Fₓ(k)=Σ_{a<x,b}Rₐᵦ binom(k(x−a)−b+m−1,m−1). For multiples of four with k≥4(B+1), this is exactly [t^{kx}]Cλμ(k). Isolate the real roots of each Fₓ and test for an admissible integer in each negative interval.",
    "progress_signal": "A negative interval containing an admissible k gives the explicit degree d=kx and exact integer Fₓ(k). If none does, the tested rays are excluded for every admissible k, not just sampled values."
  },
  {
    "idea": "Use the dual arrow to test a change in an interlacing bound: λ′=(r+3,r+2,r+1,r), μ′=(2r+3−e,r+2+e,r+1), with r=4,6 and e=−1,0,1.",
    "why": "As e varies, μ′₂ crosses λ′₂ while the size stays fixed. This changes which middle weights are available in Whittaker branching. Unlike the rectangle searches, the dual projection is against a nonconstant Macdonald polynomial: removing the determinant power leaves (3,2,1), small enough to compute exactly.",
    "compute": "Hall duality gives Cλμ(k)=hₖ(λ)[Pλ′(t,tᵏ)]Wμ′(t). For k=2,3,4 work in four variables with P=(x₁x₂x₃x₄)ʳP₍₃,₂,₁₎(x;t,tᵏ), W=Pμ′(x;t,0), and Δ=∏_{i≠j}∏_{a=0}^{k−1}(1−tᵃxᵢ/xⱼ). Compute W by interlacing and take the exact quotient hₖ(λ)CT(W(x)P(x⁻¹)Δ)/CT(P(x)P(x⁻¹)Δ). Scan all degrees.",
    "progress_signal": "A negative quotient coefficient gives an original-arrow candidate with λ and μ obtained by conjugation; reproduce that degree by primal horizontal-strip branching. A negative term in the unnormalized constant term does not count."
  },
  {
    "idea": "Test the mixed near-column target μ=(3,2,1^{n−5}) against λ=(r+2,r+2,r,r,2,1), n=4r+7, for r=4,6,8 and k=2,r,r+1.",
    "why": "This target is neither a hook nor a two-column partition. Its Hall-dual projection combines six elementary-basis terms with signs, yet only three boxes need to be removed from λ to evaluate it. That makes full-degree tests feasible up to size 39 without constructing a size-39 transition matrix.",
    "compute": "Invert the Hall–Littlewood vertical Pieri rule (6.6) to express Pμ in e_{n−j}eη, where (j,η)=(0,∅),(1,(1)),(2,(2)),(2,(1,1)),(3,(3)),(3,(2,1)). Use Q′μ=bμPμ[X/(1−t)] and pair with Jλ by coproduct. For each remaining ν⊆λ of size n−j, the large elementary pairing is ⟨Jν,e_{n−j}[X/(1−t)]⟩=q^{n(ν′)} by the leading principal-specialization coefficient in §2.6. Compute the skew factor of degree j≤3 by branching, retain the integral-form normalization, then substitute q=tᵏ and divide the summed pairing by (1−t)ⁿ.",
    "progress_signal": "Record the first negative degree and the six exact contributions that sum to its coefficient after normalization. If all nine polynomials are nonnegative, that strengthens the existing evidence for positivity specifically for a mixed near-column target."
  }
]
