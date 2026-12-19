[
  {
    "idea": "Test the first collision of two q-degrees for λ=(a+2,a+1,a,2,1), μ=(a+1,a,a−1,3,2,1), with a=4,5,7 and k=41,67.",
    "why": "Three boxes leave distinct rows and enter three other rows. The q-degrees below 3 cannot contribute, so degrees 3k≤d<4k isolate the q³ term, while 4k≤d<5k allow the q⁴ term to cancel it. This tests a specific cancellation without computing a full transition matrix.",
    "compute": "Write Pλ(q,t)=ΣqʲFⱼ in Hall–Littlewood coordinates. Set F₀=Pλ(t), Dᵢf=[qⁱ]f[X−qX] plethystically, and let Π retain only indices strictly dominated by λ. Macdonald orthogonality gives Fⱼ=−ΠΣᵢ₌₁ʲDᵢFⱼ₋ᵢ. Compute only through j=4: Dᵢ removes and reinserts i boxes by skew expansion, so discard states too far from μ to reach it with the remaining moves. Extract [Pμ]hₖ(λ)(t³ᵏF₃+t⁴ᵏF₄) modulo t⁵ᵏ.",
    "progress_signal": "Record the least negative coefficient and its (λ,μ,k,d), distinguishing an isolated q³ failure from a collision. If neither occurs, the entire range d<5k is certified for each tested tuple."
  },
  {
    "idea": "Look for interior negatives in hook targets μ=(m,1ᵇ) against λ=(2r,2r−2,…,2), with r=4,5,6, m=r−1,r,r+1, b=|λ|−m, and k=2,4,7.",
    "why": "For these targets the exact coefficient is an alternating sum indexed by a single horizontal strip. The staircase supplies many terms of both signs, but even the size-42 source has only 3⁶ interlacing subpartitions. That makes every degree accessible, not just the endpoints.",
    "compute": "Let Φλη be the coefficient of z^(|λ|−|η|)Jη[X] in Jλ[X+z], at q=tᵏ. Compute C=(t;t)ᵦ/(1−t)^|λ| times Ση(−1)^(b−|η|) Φλη q^(Σᵢ binom(ηᵢ,2)), summing over interlacing η with |η|≤b. The formula follows from Q′_(m,1ᵇ)=(t;t)ᵦΣⱼ₌₀ᵇ(−1)ʲh_(m+j)e_(b−j)[X/(1−t)] and the dual principal specialization of Jη. Sum exactly before dividing or inspecting signs.",
    "progress_signal": "Scan the complete quotient for each tuple. A negative summand is expected and irrelevant; the certificate is a negative integer at a specified degree of the quotient. A clean run certifies all degrees of 27 entries."
  },
  {
    "idea": "Test the upper 61 coefficients for λ=(4²ʳ,2ʳ), μ=(3²ʳ,2²ʳ), with r=3,4; superscripts denote multiplicities. Use reciprocal Hall–Littlewood parameters rather than constructing the large-k Macdonald polynomial.",
    "why": "At distance j<k from the top degree, Macdonald corrections involving q disappear after reversal. Any negative there would persist at the same offset for every k>j. This targets a different mechanism from the low-degree collision: only a Hall–Littlewood change of basis can supply the sign.",
    "compute": "Put n(ρ)=Σᵢ(i−1)ρᵢ, δ=n(μ)−n(λ), and D=k n(λ′)+n(μ). Modulo tᵏ, tᴰCλμ(k)(t⁻¹) equals hₖ(λ)t^δ bλμ(t⁻¹,t): monic Macdonald P is invariant under simultaneous parameter inversion, and deg Kνμ≤δ for μ≤ν≤λ, so replacing Pλ(tᵏ,t) by Pλ(0,t) loses no retained term. Compute b exactly as [Wλ′(t)]Wμ′(t⁻¹) by Whittaker branching and triangular elimination in four variables. Take k=61 and apply the shift before truncating.",
    "progress_signal": "A negative at offset j gives the explicit witness k=61, d=D−j; verify that coefficient by direct Macdonald branching. If all offsets 0 through 60 pass, those offsets are certified for both pairs for every k≥61, since the retained hook coefficients also stabilize."
  }
]
