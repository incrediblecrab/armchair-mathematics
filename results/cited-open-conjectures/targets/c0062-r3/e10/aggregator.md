[
  {
    "idea": "Use vertical Pieri to test hook sources against rectangles, starting with λ=(14,1), μ=(5,5,5), k=5.",
    "why": "This has the lowest setup cost: a rectangle has just one predecessor for each vertical-strip size. The row theorem supplies the inputs but does not determine the sign after subtraction.",
    "compute": "Let R(η) be the normalized row-source coordinate from row Cauchy, and write [i]=[i]_t. For μ=(w^h), N=wh, set C₀=R(μ). For λⱼ=(N−j,1^j), s=N−j and νⱼ=(w^(h−j),(w−1)^j), compute [ks]Cⱼ=[ks+j][j]_t! {h choose j}_t R(νⱼ)−[j]Cⱼ₋₁. Start with j=1, w=5,…,9, h=3,4, k=w−1,w,w+1; then use w=3, h=5,…,9, j≤h−2, k=h−1,h,2h+1. For the nonrectangular variant λ=(3m,1), μ=(2m,m,1), replace [h]R(ν₁) by the sum of [multiplicity of the removed part]R(μ−corner) over removable corners.",
    "progress_signal": "For the seed, scan the exact quotient ([71][3]R(5,5,4)−R(5,5,5))/[70]. In the nonrectangular variant, R(40,20,1) has coefficient 1 at k=5, d=110; that checks the subtracted term, not the answer. Confirm any negative quotient coefficient by monomial triangular inversion."
  },
  {
    "idea": "Test two-row sources one box short of a first-row cut, using only row coordinates and one-box weights.",
    "why": "The rectangular tail needs only two distinct row coordinates. Tails with two or three removable corners then test the same subtraction without requiring a full transition matrix.",
    "compute": "Take λ=(L,B), μ=(L−1,δ), |δ|=B+1. Write Rδ for the monic row coordinate at q=t^k, ψᵖ for monic branching at (p,t), and vᵖ for one-box Pieri. Over τ obtained by removing a corner of δ, form D=(Στ Rτ v⁰_{δ/τ}−Rδ)/vᑫ_{(B,1)/(B)}. The desired coordinate is the normalized hook product of λ times ψᑫ_{λ/(B+1)}Rδ+ψᑫ_{λ/(B,1)}D−Στ Rτ ψ⁰_{(L,τ)/δ}. Start with B=3m−1, L=B+1 or B+2, δ=(m,m,m), 3≤m≤8, k=m or 2m+1. Reuse the calculation for δ=(m+1,m,m−1), 3≤m≤7; then take B=2m, L=B+1, δ=(m,m,1), 4≤m≤12, k∈{2,m−1,m,m+1,2m+1}.",
    "progress_signal": "Scan the complete polynomial after hook multiplication and cancellation. The first rectangular-tail case is λ=(9,8), μ=(8,3,3,3); a negative integer at a specified (k,d) can be checked directly in four variables."
  },
  {
    "idea": "Project the one-box perturbation of a width-three rectangle by a three-variable constant term; test only the smaller member of each complement pair.",
    "why": "This retains the rectangle scan's Gaussian branching calculation but introduces one genuine subtraction. Complement pruning saves more than duplicate work: the larger source adds positive hook factors, so it cannot fail if the smaller member passes at the same k.",
    "compute": "Set λ=(3^(a−1),2,1), μ=(2^b,1^(3a−2b)), D=x₁x₂x₃, S=e₁e₂/D, Y=P_(3a−b,b)(x;t,0)/D^a. Let M(f)=CT(f ∏_{i≠j}∏_{h=0}^{k−1}(1−t^h xᵢ/xⱼ)). Compute Y by Gaussian branching. The normalized coordinate is Hλ·(M(YS)M(1)−M(Y)M(S))/(M(S²)M(1)−M(S)²), where Hλ=∏_{s∈λ}[k arm(s)+leg(s)+1]_t. Start with 5≤a≤12, b=a−1,a,a+1 and k=a−1,a,a+1; extend to |b−a|=2 and the proposed k=2,5,2a+1. Before computing moments, replace (a,b) by (2a−b,3a−2b) if this decreases a, keep k fixed, and skip already covered sizes and tuples.",
    "progress_signal": "Scan every coefficient after exact division, especially at b=a where the rectangular lower-edge formulas meet. Verify any negative by expanding P_(3a−b,b)(x;t,0) in the three-variable Macdonald basis and applying the smaller source's own hooks."
  },
  {
    "idea": "Test non-hook targets (p,s,1^b) by two-letter branching, starting where a one-box prefix deficit leaves only three terms.",
    "why": "This is the cheapest test of the signed two-letter kernel. It also gives a way to separate the effect of breaking a prefix cut from that of moving one tail box into the second row of a hook.",
    "compute": "Define F(p,s,b) as (−1)^b(t;t)_b times [z^p w^s u^b] of (1−w/z)Jλ[z+w−u/(1−t);q,t]/((1−tw/z)(1−u/z)(1−u/w)), expanding in w/z, u/z, u/w. Branch off z,w and evaluate the residual Jν as (−u)^|ν|q^Q(ν). First take λ=(m+1,m,2^(m−2)), p=s=m, b=2m−3, 5≤m≤10, k∈{2,m−1,m,m+1}; only letter-degree pairs (m,m), (m+1,m−1), (m+1,m) are needed, using symmetry. Next take λ=(2m,2m,m,m), p=s=2m−r, b=2m+2r, r=1,2, 3≤m≤9, k=m,m+1: only 2m≤|ν|≤2m+2r survives. Reuse that source for (p,s,b)=(2m−1,2,4m−1), 4≤m≤8, k=m−1,m,m+1.",
    "progress_signal": "Use r=0 solely as an equal-prefix control. For the new targets, scan F(t^k,t)/(1−t)^|λ| after exact division; reproduce any negative degree by vertical Pieri inversion."
  },
  {
    "idea": "Compare the moving upper-edge band for the two size-two tails (2) and (1,1).",
    "why": "Both targets share the prefix (3m,3m−2), but neither is the logged target (3m,3m−1,1). Only m degrees per target are needed, and direct extraction avoids assuming that the logged edge congruence transfers to either one.",
    "compute": "Use λ=(4m,2m), k=m. For μ=(3m,3m−2,2) take 4≤m≤12; for μ=(3m,3m−2,1,1) take 3≤m≤16. In ℓ=length(μ) variables extract [z^μ] from Jλ(z;t^m,t)/(1−t)^(6m) times ∏_{i<j}(1−zⱼ/zᵢ)/(1−tzⱼ/zᵢ), expanding in zⱼ/zᵢ. Test d=mQ(λ)+n(μ)−h for 2m≤h<3m. For the singleton pair the two-letter column-tail formula is cheaper: only ν=∅,(1),(2),(1,1) survive.",
    "progress_signal": "The first exact bands are d=595,…,598 for ((16,8),(12,10,2),4) and d=247,…,249 for ((12,6),(9,7,1,1),3). A hit is a negative coefficient in one of the normalized coordinates, independently reproduced by Pieri inversion."
  },
  {
    "idea": "Use the two-letter kernel to test the first overlaps of q-layers for repeated-row and staircase sources.",
    "why": "The log found negative individual layers that disappeared in the final sum. These non-hook targets test that cancellation directly; adjacent staircase targets can reuse the same branching data.",
    "compute": "Use F(p,s,b) above. For λ=(m,m,m−2), (p,s,b)=(m−1,m−2,m+1), 6≤m≤12, test 2≤k≤3m. Put fᵢ=[q^i]F/(1−t)^|λ| and v=min{i:fᵢ≠0}. For j=1,2 and 0≤h<k, compute the complete coefficient at d=(v+j)k+h as Σ_{i=0}^j [t^((j−i)k+h)]f_{v+i}. For staircase λ=(m,…,1), n=|λ|, take (p,s,b)=(m−r,r,n−m), r=2,3, 6≤m≤8, and test j=2 for 2≤k≤4m. Also scan full polynomials for p=s=m−3, b=n−2p, 6≤m≤9, k=m−1,m,m+1, reusing any overlapping staircase case.",
    "progress_signal": "Record (λ,μ,k,d) and the signed integer for the complete overlap, not the worst layer. Confirm a negative sum by specialized Hall–Littlewood triangular subtraction without using the q-layer decomposition."
  },
  {
    "idea": "Test a one-box deficit after two rows with a four-variable calculation split into two alphabets.",
    "why": "This probes a different cut from the first-row tests. It costs more, but every correction from the equality case factors into known row coordinates, providing an independent check on the subtraction.",
    "compute": "Take λ=(4m,2m,2m), μ=(3m,3m−1,m+1,m), 2≤m≤6, k∈{m−1,m,m+1} with k≥2. In two-letter alphabets X,Y extract the P_(3m,3m−1)(X;t)P_(m+1,m)(Y;t) coordinate of the normalized Jλ[X+Y]. Subtract the contributions from targets whose first two parts sum to 6m. Their top pair must be (3m+1,3m−1) or (3m,3m); enumerate dominated tails of size 2m and length at most two. Compute each correction's normalized coordinate by the logged equal-prefix product and its coproduct coefficient by Hall–Littlewood branching.",
    "progress_signal": "After subtracting all equality-case terms, the remaining polynomial is the requested coordinate. Check any negative degree by a single four-letter extraction with no prefix subtraction."
  }
]
