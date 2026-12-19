[
  {
    "idea": "Test two-arm hooks on the core (4r,3r,2r,r)/(2r), starting at r=2. Translate the core by (v,v), add v cells north of its northeast cell c, then h cells east of the upper endpoint, with v,h≥2. The staircase-core hook is the same test.",
    "why": "One polynomial per core decides whether any of infinitely many hook lengths has a negative linear coefficient. Unlike a single long arm, two arms can concentrate the sign test at any interior point of [0,1].",
    "compute": "With labels 1,…,t, let F(t,p) count core fillings with c=p. On order ideals set Z[I,J]=1[I⊆J] and E[I,J]=Z[I,J]·1[c∉I,c∈J]. Then F(t,p)=(Z^(p−1) E Z^(t−p))[∅,core], with powers evaluated by the finite binomial expansion in Z−Id. Expand F(0,p)=Σ_j a_j binom(p−1,j) and set A(x)=Σ_j a_j(−x)^j. The exact linear coefficient is Σ_j (−1)^j a_j (v+j)!h!/(v+h+j+1)!.",
    "progress_signal": "Isolate the signs of A on [0,1]. A negative interval guarantees a witness: take v/(v+h) inside it and increase the lengths until the displayed rational sum is negative. If A≥0, every hook on that core passes the linear test. For the staircase (3,2,1), A(x)=4x²(1−x)², so skip that core for this test."
  },
  {
    "idea": "Search both width-two diagonal families: μ=(2n,2n−2,…,2), λ=(2n+2,2n+1,μ₁,…,μₙ); and λ=(1+jh) for j=n+1,…,0, μ=(1+jh) for j=n−1,…,0, with n≥1 and h≥2.",
    "why": "These are the cheapest broad searches for a negative coefficient of any degree. Increasing the number of interlacing reversals never increases the slice width.",
    "compute": "Encode a slice (a,b) by (p,q)=(a,b+1), and put H[i,j]=1[i≤j] on 0,…,t. For the first family apply (H Hᵀ)^n to the columns 1 and p; for the second apply (Hᵀ H^(h−1))^n to binom(t+h−1−p,h) and 1. Sum the two-column determinants over row pairs p<q. These are the filling counts by Cauchy–Binet. Prefix and suffix sums give all evaluations at t=0,…,N in O(N³) arithmetic operations, where N is the cell count.",
    "progress_signal": "Interpolate every coefficient exactly. The initial linear coefficients 9/140 and 1/30, respectively, are implementation checks, not witnesses; a negative higher coefficient counts even if the linear term stays positive."
  },
  {
    "idea": "Merge the free first-row extensions into one marked-core search. Start with (7,6,4,2)/(3,1) and (b+2,b+1,b,3,1)/(b,2), b≥5; then use the larger five-row cores. Keep the last shared cell in the core even when it has a neighbor below.",
    "why": "A single row-prefix dynamic program replaces separate tableau-insertion, rectification, and two-boundary calculations. For each core it screens every nonnegative arm length, not just a cutoff.",
    "compute": "For a d-cell core, count strict chains of k order ideals from empty to full, recording the step s at which the top-right cell enters; call the counts A(k,s), with k the number of strict inclusions. For an n-cell east extension the full polynomial is Ωₙ(t)=Σ_{k,s} A(k,s) binom(n+k−s,k−s) binom(t+n,n+k). Thus multiplying [t]Ωₙ by (n+1)⋯(n+d) gives a polynomial in n of degree at most d−1.",
    "progress_signal": "Isolate the numerator's real roots and test the integer points in its negative intervals. This either supplies an exact arm length and coefficient or rules out every linear witness for that core. The same binomial sum certifies higher coefficients at any specified length."
  },
  {
    "idea": "Screen notches by free-source path minors. Prioritize λ=(ar,a(r−1),…,a), μ=(b,c), with even r≥4, a≥2, λ₄<b≤λ₃ and λ₅<c≤λ₄, taking λ₅=0 for r=4.",
    "why": "At fixed outer shape the linear coefficient is affine in each notch coordinate separately, so only four corners need evaluation. The same path calculation covers the five-row one-notch proposals without a separate search over every notch.",
    "compute": "For s=length(μ), use fixed sources (μᵢ,i), then r−s sources at x=1 with increasing heights from s+1,…,t+r−1; sinks are (λⱼ,t+j−1). Sum the path determinants over free heights, using binom(dx+dy,dx) for reachable sinks and zero otherwise. Pairing free sources by Pfaffian minor summation accelerates this exact count. Interpolate at t=0,…,|λ|−|μ|. For λ=(5m,4m,3m,2m,m), μ=(4m+1−b), the linear term is independent of 1≤b≤m. For λ=(a+1,a,b+4,b+2,b), a≥b+6, μ=(m), it is at most cubic in 2≤m≤b.",
    "progress_signal": "A negative corner certifies the two-notch family; four nonnegative corners exclude its whole notch box for the linear test. For the cubic, check endpoints and integers adjoining stationary points. Neither reduction excludes higher-degree witnesses."
  },
  {
    "idea": "Iterate the three-cell-row transfer for λ=(b+2m,b+2m−2,…,b,1), μ=(λ₁−3,…,λₘ−3), with m≥1 and b≥4.",
    "why": "The number of overlapping squares grows with m, but only two boundary entries matter. The recurrence can compute a chosen low-degree coefficient without constructing the full order polynomial.",
    "compute": "Set H₀(s)=t binom(s+b−3,b−2)−2 binom(s+b−3,b−1). One transfer has kernel K(s,u)=min(s,u)(t+1−max(s,u)) on 1,…,t, and Ω(t)=(K^(m+1)H₀)(1). Symbolically, if H(s)=Σ_k c_k(t) binom(s,k), put B(s)=Σ_k c_k(t) binom(s+1,k+2); then KH(s)=sB(t+1)−(t+1)B(s).",
    "progress_signal": "Iterate modulo t^(d+1), starting with d=1. A negative rational [t^d] at specified (m,b) is a certificate directly from the weak-filling transfer."
  },
  {
    "idea": "For a top row meeting the rest in one column, test successive differences. Use the straight bottom core B=(b+1,b,c), b≥3, 1≤c≤b−2, and the proposed skew shape (b+r+1,b+1,b,c)/(b+1), r≥2.",
    "why": "This turns the search into a monotonicity test on straight shapes: an increase in two consecutive linear coefficients is precisely a skew counterexample. It also removes a duplicate search direction for the seven-cell two-chain seed.",
    "compute": "Let F_k be the order polynomial of (b+1+k,b,c). Counting all weak r-cell rows and subtracting those starting strictly above the core endpoint gives Ω(t)=binom(t+r−1,r)F₀(t)−F_r(t)+F_{r−1}(t). Compute F_k by the marked-core chain sum; [t]Ω=[t](F_{r−1}−F_r). For fixed b,c, clearing the positive arm denominators gives a univariate polynomial in r.",
    "progress_signal": "Test all integer r by root isolation. For the related two-chain family (a+b+5,b+4,2,1)/(b+4,1), only higher coefficients merit searching: with w=a+b its linear coefficient is 6(3w+13)/((w+3)⋯(w+7))>0. Indeed, the five-cell core consisting of a diamond followed by one cell, extended j steps east from the diamond's northeast cell, has linear coefficient 1/(j+2)−3/(j+4)+2/(j+5); the required difference is at j=w+1 and j=w+2."
  },
  {
    "idea": "Use two marked staircase boundary entries for λ=(r+a−1,r,r−1,…,1), μ=(r−1), r,a≥3.",
    "why": "The two-column overlap is not covered by the one-column subtraction. Schur branching here counts the interlacing diagonals of unmarked weak fillings and avoids enumerating all staircase ideals.",
    "compute": "Form S(y,z)=Σ_{ν⊆((t−1)^r)} s_ν(y,z,1^(r−2)) by the bounded Littlewood alternant. For 0≤q≤p<t, M_pq=[y^(p+1)z^q](y−z)S counts staircase completions for each q≤x≤p. With H_j(s)=binom(s+j−1,j), sum M_pq·(H_a(t)−H_a(p)−(t−p)H_{a−1}(x)) over p,q,x. The x-sum is a hockey-stick sum.",
    "progress_signal": "For N=a+r(r+1)/2, the counts at t=1,…,N together with Ω(0)=0 determine every coefficient exactly. Require a negative coefficient of this full count, not a negative term of the boundary subtraction."
  },
  {
    "idea": "Test rectangles missing a six-cell southwest staircase: N=p+q+4, λ=(N,N−1,…,q+1), μ=(p,p−1,…,1), q>p≥1.",
    "why": "Four free diagonal entries suffice for every rectangle size. This gives a structurally different search from arm extensions, though its symbolic products are more expensive.",
    "compute": "Write u=(T repeated p times,z₁,z₂,z₃,z₄,0 repeated q times) and W(T,z)=∏_{i<j}(uᵢ−uⱼ+j−i)/(j−i). Diagonal interlacing gives Ω(t) by summing W over t−1=T≥z₁≥z₂≥z₃≥z₄≥0. For the linear term alone, form G(x)=Σ_{x≥z₂≥z₃≥z₄≥0} W(−1,(x,z₂,z₃,z₄)) by polynomial summation. Then [t]Ω=Σ_k B_k[x^k]G(x), with B₁=−1/2.",
    "progress_signal": "A negative Bernoulli sum at explicit p,q is an exact certificate. If it is nonnegative, retain T=t−1 in the nested sums to test higher coefficients; individual signed Weyl or Bernoulli terms do not decide the conjecture."
  }
]
