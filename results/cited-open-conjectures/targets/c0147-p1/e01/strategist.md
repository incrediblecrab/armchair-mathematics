[
  {
    "idea": "Test the balanced Schur target λ=(m,m,m) against Macdonald shape μ=(2m,m), for 3≤m≤12 and k=3,4,5.",
    "why": "The Kostka number K_{μ,λ}=m+1 grows with m, but Schur extraction subtracts twice the same neighboring monomial coefficient. This gives a specific cancellation that monomial positivity does not control.",
    "compute": "Let M(a,b,c) be the coefficient of x₁^a x₂^b x₃^c in J_μ(x;q,q^k)/(1−q)^(3m). The three-variable alternant gives [s_λ] exactly as M(m,m,m)−2M(m+1,m,m−1)+M(m+1,m+1,m−2)+M(m+2,m−1,m−1)−M(m+2,m,m−2). Compute each M using Bhattacharya (22)–(24): sum over horizontal-strip chains ∅⊂(a)⊂η⊂μ with |η|=a+b, then multiply by ∏_{c∈μ}[arm(c)+k(leg(c)+1)]_q.",
    "progress_signal": "A negative coefficient at degree d in the five-term sum certifies (μ,λ,k,d). Keeping the five integer contributions at d makes the cancellation independently checkable."
  },
  {
    "idea": "At k=2, search just inside an exact vanishing boundary. Take λ=(m+2,m+1,m,m−1,m−2), β=(2m+3,2m−1,m−2), and μ=(β₁−h,β₂,β₃+h), for 3≤m≤10 and h=1,2,3.",
    "why": "In H=s_λ(y₁,qy₁,y₂,qy₂,y₃,qy₃), the largest dominant weight is β: the first i variable pairs can occupy at most the first 2i rows of λ. Outside this bound the desired coefficient vanishes; just inside it, subtraction of higher Macdonald terms determines the sign.",
    "compute": "By the Macdonald Cauchy identity, [P_μ(Y;q,q²)]H=[s_λ]Q_μ(X;q,q²). Compute this by descending monomial elimination only on μ≤σ≤β. Both partial sums vary by at most h, so there are at most (h+1)² shapes. Obtain the needed H coefficients by SSYT branching over the three letter pairs, and the P coefficients by (22)–(24). Multiply the result by ∏_{c∈μ}[arm(c)+1+2leg(c)]_q to convert Q to the normalized J.",
    "progress_signal": "Record the first negative q coefficient after the Q-to-J factor, not a negative intermediate subtraction. If none occurs, the full polynomials rule out these three distances from the boundary for every listed m."
  },
  {
    "idea": "Search unbounded k at degrees where a new power of t first contributes. Start with μ=(r,3,1), λ=(r−2,3,2,1), for r=5,6,7.",
    "why": "Writing F(q,t)=[s_λ]J_μ(q,t), a signed term q^a t^j enters degree jk+a after specialization. A fixed small-k sweep does not test whether that contribution overtakes the earlier layers at a larger integer k.",
    "compute": "Set n=|μ| and A=Σ_i binom(μ_i,2). Equation (2.5) bounds deg_q F by A, so one exact four-variable alternant calculation of F(q,q^(A+1)) using (22)–(24) recovers every coefficient f_ab=[q^a t^b]F by decoding exponent a+(A+1)b. For d=jk+h, 0≤h≤A and k>A, the normalized coefficient is Σ f_ab binom(n−1+d−a−kb,n−1), summed over b<j or b=j and a≤h. This is a polynomial in k for each fixed j,h. Test its integer sign intervals by exact real-root isolation, prioritizing offsets with f_hj<0.",
    "progress_signal": "A negative interval counts only if it contains an integer k>A; substitute that k back into the binomial sum and report (μ,λ,k,jk+h,value). No such integer rules out the tested degree rays for all k>A, not just sampled k."
  }
]
