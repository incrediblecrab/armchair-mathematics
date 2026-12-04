[
  {
    "idea": "Reuse the five-variable calculation for μ=(6,4,3,1), then extend it to long targets by removing forced zeros.",
    "why": "One branching calculation serves every remaining λ≤μ of length at most five. Skip the two all-k pairs already certified. The long target λ=(2,2,1^10) needs a separate solve, but its first three specializations vanish and can be removed before interpolation.",
    "compute": "For the short targets, recover N=[s_λ]J_μ from N(q,q^25). For the long target, the sum of the first j parts of λ is less than μ₁ for j=1,2,3, forcing N(q,q^j)=0. Compute N(q,q^19) by conjugate branching, divide by ∏_{j=1}^3(q^j−q^19), and decode the quotient in base exponent 19. The same procedure applies next to ((8,5,2),(2,2,1^11)) with five roots and base 25, then ((11,4,3,1),(3,2,1^14)) with seven roots and base 37.",
    "progress_signal": "Scan the small k first; use exact degree chambers for the tail. Restore all removed factors before judging a sign. The existing evidence favors positivity: only a negative [q^d]F_k at explicit (μ,λ,k,d), independently reproduced from (2.1) and (1.1), changes that conclusion."
  },
  {
    "idea": "Test sparse hook coefficients, starting with k=3, μ=(5,3,2,1), λ=(4,1^7).",
    "why": "The first test needs only four surviving branching terms and degrees 0 through 33. It tests a subtraction that the sign-target vanishing result does not decide.",
    "compute": "Let C_ρ be the cell product (1.1) at t=q^k. For horizontal strips μ/ν of size j, sum H_j=(1−q)^(−|μ|) Σ ψ_{μ/ν}(C_μ/C_ν)∏_{(i,b)∈ν}(q^(b−1)−q^(ki)), where ψ is the one-letter P-branching coefficient. Discard ν₁>k. The target is H₃−H₂ throughout the family μ=(k+2,k,k−1,1), λ=(4,1^(|μ|−4)). Reuse the calculation for k=3, μ=(6,3^h,2,1), hook first part 5, using H₅−H₆; then for k=4, μ=(7,4,3,2,1), hook first part 6, using H₅−H₄+H₃.",
    "progress_signal": "At the first seed, exactly three size-three strips and one size-two strip survive. Expand their normalized difference, not the individual summands."
  },
  {
    "idea": "At k=3, invert a four-shape dominance interval before trying the two nine-shape families.",
    "why": "For μ=(9,7,5), λ=(4,3,3,3,2,2,2,1,1), grouping the letters in triples bounds every weight of S=s_λ[Y+qY+q²Y] by Γ=(10,7,4). Only two partitions lie strictly between μ and Γ.",
    "compute": "In three variables, solve for b=[P_μ]S in descending dominance order on Γ, (9,8,4), (10,6,5), μ. Multiply b by ∏_c[arm(c)+1+3leg(c)] and scan degrees 0 through 80. Next use λ=(u+2,u+1,u+1,u,u,u−1,1), u≥2, or λ=(h+1,h,h−1,2,2,1,1), h≥4. In both, form Γ by summing consecutive triples of parts and set μ=(Γ₁−2,Γ₂,Γ₃+2); the solve has only nine shapes regardless of the parameter.",
    "progress_signal": "Check [m_Γ]S=q^18(1+q+q²)^3 at the four-shape seed. The first nine-shape seeds give μ=(8,5,3) and (10,5,3), requiring scans only through degrees 53 and 63."
  },
  {
    "idea": "Test both near-column targets for μ=(4,3^r,2,1) in one k=2 calculation, starting at r=3.",
    "why": "The completed tall-shape scans were at k=3,4, not k=2. Three adjacent coefficients in one auxiliary variable give two new Schur coefficients, and only shapes within two boxes of the maximal intermediate shape can contribute.",
    "compute": "Put G(z)=J_{μ′}(1,q,z,qz;q²,q)/(1−q)^|μ|. Extract [z^a](1−z)G for a=r+3,r+4; the targets are λ=(2^a,1^(|μ|−2a)). Branch through subshapes of (r+3,r+2) missing at most two boxes. Then use the same extraction with letters (1,q,q²,z,qz,q²z) and parameters (q³,q) for the new k=3 seeds (μ,a)=((5,4,4,3,3,2,1),6) and ((6,5,4,3,2,1),8).",
    "progress_signal": "At r=3 the minimum z-degree is 5. Degrees 5,6,7 give both differences for λ=(2^6,1^4) and (2^7,1²); q-degrees 0 through 47 are exhaustive by reciprocity."
  },
  {
    "idea": "Test a one-box perturbation and its rectangular complement with one three-variable solve.",
    "why": "At k=2, ((15,4,2),(8,7,4,2)) is not the certified product-family target. Its complement gives a second test cheaply: exact division by a positive q-integer need not preserve coefficientwise positivity.",
    "compute": "For the perturbed pair, extract [P_μ(Y;q,q²)]s_λ(Y+qY) and multiply by ∏_c[arm(c)+1+2leg(c)] to obtain F. For the complementary pair ((14,12,1),(8,8,6,4,1)), compute q³F·∏_{j=7}^{14}[j]/([2][19]) by exact polynomial division.",
    "progress_signal": "Require zero division remainder, then inspect both complete polynomials. Positivity of the first alone does not settle the second."
  },
  {
    "idea": "Search the k=2 matching families that pass the support obstruction, starting with the smallest four-row seeds.",
    "why": "These retain competing admissible matchings, unlike the excluded balanced targets. The same finite-variable extraction works across the seeds without treating a feasible matching as proof of nonvanishing.",
    "compute": "Start with (μ,λ)=((7,6,3,2),(4,4,3,3,3,1)), ((7,6,5,2),(5,5,4,4,2)), and ((8,6,4,3),(5,4,3,3,3,3)). In four variables extract [P_μ]s_λ(Y+qY), then multiply by ∏_c[arm(c)+1+2leg(c)]. Next try μ=(2m−2,m+6,m−4), λ=(m+5,m+1,m−1,m−5), starting at m=9: just four matchings survive, and removing the determinant power reduces the three-variable Macdonald polynomial to P_(m+2,10).",
    "progress_signal": "The second four-row seed needs only degrees 0 through 55. At m=9 compare the four-matching sum with direct Schur alternant extraction through degree 160."
  },
  {
    "idea": "Escalate from two columns to the three-column target at k=3, μ=(7,5,2,2), λ=(3,3,3,2,2,1,1,1).",
    "why": "Two independent support bounds prune the nine-letter calculation. The Schur coefficient still involves six signed alternant terms, so neither bound determines its sign.",
    "compute": "For k≥3 set μ=(2k+1,k+2,k−1,2), λ′=(3k−1,k+2,3), A=(1,q,…,q^(k−1)), and H=J_{μ′}(A,uA,vA;q^k,q). Extract [u^(k+2)v³](1−u)(1−v)(1−v/u)H/(1−q)^(4k+4). Retain only terms of H with total u,v degree k+3 through k+5 and v-degree 1 through 3.",
    "progress_signal": "At k=3, compute the six signed contributions from the retained layers and scan their sum. Increase k only after the seed extraction is exact."
  },
  {
    "idea": "Use the q=1 numerator to bound the all-k tail, starting with μ=(4,3,2,1), λ=(3,2,2,2,1).",
    "why": "This bounds individual coefficients, not moments, and remains useful when a chamber has negative forward differences. Rank it after the sparse tests because a valid cutoff can still leave many exceptional k.",
    "compute": "Recover N from t=q^11. Check N(q,0)=q²(2+2q+q²) and N(1,t)=5(1−t)^4(1−t²)^3(1−t³)^2(1−t⁴). Let L be the sum of absolute coefficients of (N(q,t)−N(1,t))/(1−q). For k≤d≤10k the positive product contributes at least 5 binom(k+8,9), while the absolute error is at most L binom(10k+8,8). Use N(q,0) for d<k and reciprocity above 10k. Test the finite exceptional range by exact binomial sums or chamber polynomials. Reuse this method for the two proposed tall targets at r=3, skipping k=3,4, and for ((8,4,4),(6,6,3,1)), skipping its certified k=2.",
    "progress_signal": "An explicit cutoff plus exact checks of the exceptional lattice points certifies a pair for all k. Failure of the bound is only a reason to compute the actual scalar coefficient."
  }
]
