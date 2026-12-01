[
  {
    "idea": "Search pencil-deleted projective geometries first, especially rank 7 with only two directions retained. In F_p^r project onto F_p² and keep points whose image lies in one of p+1−t chosen directions and is nonzero, for 0≤t≤p−1.",
    "why": "At r=7, t=p−1, four roots approach −1 as p grows. This gives a specific place to look for nonreal splitting. The search is cheap: every coefficient of H* is affine in t.",
    "compute": "Write G_p(a,b) for a Gaussian binomial and S_d=1+x+⋯+x^d. The definitions give KH*=B, where K_uv=(−1)^d S_d and B_uv=(−x)^d for rank gap d. Thus with Z_fg counting type-g superflats of a fixed type-f flat, compute h_top=1 and h_f=(−x)^corank(f)−Σ_g Z_fg(−1)^d S_d h_g over positive gaps. From bottom the rank-j count is G_p(r,j)−tG_p(r−1,j)+(t−1)G_p(r−2,j); above a nonzero rank-i flat it is G_p(r−i,j−i). Extract Γ from H*=(1+x)^(r−1)Γ(x/(1+x)²).",
    "progress_signal": "For r=6 or 7, disc(Γ) is respectively at most quadratic or quartic in t. For each prime p, test the endpoints and integers bracketing interior critical points exactly. Report (r,p,t), Γ and a negative discriminant; the multiple limiting root alone is not a certificate."
  },
  {
    "idea": "Test PG(6,q)⊕PG(1,q²) and PG(8,q)⊕PG(1,q²), then use the same computation for PG(2,Q)⊕PG(3,S) with independent field orders.",
    "why": "The first two families have four and six roots, respectively, coalescing at −1 in the normalized large-q limit. They require only 24 and 30 states. The rank-seven product, including its order-dual presentation via annihilators, costs 20 states and permits independently varying the two weights.",
    "compute": "For component vector dimensions i,j and field orders Q,S, normalize H_ij by Q^binom(i,2) S^binom(j,2) to get F_ij. Grouping by penultimate flat gives F_ij=1+Σ G_(1/Q)(i,a)G_(1/S)(j,b)(x+⋯+x^(d−1))F_ab, where a≤i, b≤j and d=i+j−a−b≥2. Extract Γ from F at (i,j)=(7,2),(9,2) or (3,4).",
    "progress_signal": "On S=q², Q=q, use parameter u=1/q. Isolate degree changes and discriminant zeros of the square-free gamma polynomial, testing exceptional parameters separately. A prime power q for which the Sturm count on (−∞,0) is below the specialized square-free degree is an exact witness. For (3,4), a negative cubic discriminant suffices."
  },
  {
    "idea": "Truncate the parallel connection of PG(4,q) and U_{5,n} at a common point p to rank 7, with n≥6.",
    "why": "The truncation forces competition: a proper flag cannot reach component rank 4 on both sides, since the resulting flat would have rank at least 7. The parameters q and n tune the two flag populations independently, yet a single cubic discriminant decides each case.",
    "compute": "Use proper types (i,j,e) of rank i+j−e≤6, where e records membership of p, and one top. In each component let C(i,k) count rank-k superflats: G_q(5−i,k−i) on the projective side, binom(n−i,k−i) for k<5 on the uniform side, and 1 for its top. For transitions 00,01,11,10 the counts are C(i,k)−C(i+1,k), C(i+1,k), C(i,k), 0. Multiply the component counts and use the upper-flat recurrence; the truncated top has multiplicity one.",
    "progress_signal": "The gamma coefficients have degrees at most 10 in q and 4 in n, so an exact 11-by-5 interpolation grid suffices. At fixed prime power q, isolate negative intervals of disc(Γ) in n. An integer n≥6 in one yields the parameter and exact cubic certificate."
  },
  {
    "idea": "Search rank-seven truncations of PG(n−1,q) after deleting all points of a k-dimensional vector subspace, 0≤k<n and n≥7.",
    "why": "Deletion changes the first nonzero flat of each flag but leaves every superspace of a surviving flat available. Only ranks, not individual subspaces or flag types, are needed. One univariate calculation covers infinitely many ambient dimensions.",
    "compute": "In the upper-flat recurrence, bottom has G_q(n,j)−G_q(k,j) superflats of rank j for 1≤j≤6. A surviving rank-i flat has G_q(n−i,j−i) rank-j superflats for i<j≤6. Every proper flat has one rank-seven top. Compute Γ and its cubic discriminant. At fixed q and codimension h=n−k, substitute N=q^n and q^k=N/q^h; the discriminant has degree at most 24 in N.",
    "progress_signal": "Isolate the negative intervals in N exactly and check them for admissible powers q^n, including the unbounded interval. Report (q,n,k), Γ and disc(Γ)<0, or exclude that entire (q,h) slice."
  },
  {
    "idea": "Complete the rank-six affine geometry over F_q at infinity with PG(4,s), where q=s^m and m≥2.",
    "why": "The extension degree separates two field scales without increasing rank. Only 12 flat classes and three coefficients of H* are needed, making this a low-cost test of a mixed-field construction.",
    "compute": "Take columns (1,v) for v∈F_q^5 and the subfield projective points (0,w) at infinity. Use infinity types I_i of rank i and affine types A_k of rank k+1, for 0≤i,k≤5. The nonzero upper counts are Z[I_i,I_j]=G_s(5−i,j−i), Z[A_k,A_l]=G_q(5−k,l−k), and Z[I_i,A_k]=q^(5−k)G_q(5−i,k−i). Apply the upper-flat recurrence modulo x³. With h_i=[x^i]H*, the quadratic gamma discriminant is D=h₁²+2h₀h₁+5h₀²−4h₀h₂.",
    "progress_signal": "At fixed s, isolate the negative intervals of D(s,q) and check whether any contains a power s^m with m≥2. The tuple (s,m,h₀,h₁,h₂,D<0) certifies failure."
  },
  {
    "idea": "Compare projective geometries joined at a common point, with and without that point deleted. Start with component ranks (3,4) and (4,4); then test three rank-three planes.",
    "why": "A flag switches at most once from avoiding the common point in its span to containing it. Deleting the point removes exactly one flat type, so the retained and deleted constructions can be compared using the same table. The two-factor deleted cases need only 23 or 31 types.",
    "compute": "For component ranks r_i and field orders q_i, index types by (a,e), with 0≤a_i<r_i, e the common-point bit, and rank Σa_i+e. Omit (0,1) after deletion. For lower f=(a,e) and fixed upper g=(b,E), the subflat count is Z_fg=∏G_qi(b_i,a_i)q_i^(a_i(E−e)) when e≤E, otherwise zero. With these lower counts form K_fg=Z_fg(−1)^d S_d and B_fg=Z_fg(−x)^d; take the bottom-to-top entry of K⁻¹B. This matrix order matters because Z counts subflats, not superflats.",
    "progress_signal": "Test the quadratic gamma discriminant for the (3,4) 2-sum and the cubic for (4,4). For the three-plane deletion, the slice (2,q,q²), q=2^m, tests unequal orders with 53 types and one variable. A negative specialized discriminant and the field orders certify the corresponding matroid."
  },
  {
    "idea": "Test the rank-six truncation of PG(3,q)⊕PG(3,s), rather than treating it as an untruncated product.",
    "why": "Truncation preserves three different kinds of rank-two intervals below proper flats but replaces all upper ranks by a single top. This couples the field orders in a way absent from the product calculation, at a cost of only 19 proper types.",
    "compute": "Use proper types (i,j) with 0≤i,j≤4 and i+j<6. The upper count from (i,j) to (a,b) is G_q(4−i,a−i)G_s(4−j,b−j); the count to the new top is one. Compute H* by the upper-flat recurrence modulo x³. Set A=h₀, B=h₁−5h₀, C=h₂−3h₁+5h₀ for h_i=[x^i]H*.",
    "progress_signal": "For fixed q, isolate the negative intervals of B²−4AC in s. A prime power s in one gives an exact certificate (q,s,A,B,C,B²−4AC)."
  },
  {
    "idea": "Test tip-deleted parallel connections of lines with two leg sizes: columns e_i+h e₀, with 1≤h≤2 on a legs and 1≤h≤n on b legs, omitting e₀. Start at k=a+b=8.",
    "why": "This varies rank and leg imbalance without enumerating exponentially many flats. Unlike a limit argument, the symmetric-function formula retains the exact correction caused by deleting the tip.",
    "compute": "Let A_j be the Eulerian polynomial, A₀=1. Put B_j=Σ_i binom(j,i)x^(j−i)A_i, D_j=Σ_i(−1)^(j−i)binom(j,i)A_i and c_j=[z^j](1+2z)^a(1+nz)^b. Grouping chains by their unique transition to a flat spanning the tip gives H*=Σ_j c_j B_j D_(k−j)−(1+x)A_k. At fixed positive a,b this is polynomial in n.",
    "progress_signal": "Screen integer n≥3 by exact Sturm counts on the square-free gamma polynomial. To cover the whole n-range, isolate sign changes of the principal minors of the Newton-sum Hermite matrix after clearing positive denominators. One negative minor at (a,b,n) suffices."
  },
  {
    "idea": "Use one Dowling-lattice sweep for cyclic Dowling matroids and complete-graph cycle matroids. Test group orders m≥3 from rank 6, and m=1 from rank 8, corresponding to K₉ onward.",
    "why": "The cyclic Dowling representation uses e_i and e_i−ζ^a e_j, with ζ a primitive m-th root; at m=1 this is M(K_{r+1}). It is inexpensive but lower priority: rank 5 is already real-rooted for all proposed orders, and K₈ also passes an exact check.",
    "compute": "A corank-k flat has upper interval Q_k. Set W(0,0)=1 and W(j,k)=W(j−1,k−1)+(1+mk)W(j−1,k), zero out of range; these are flat counts, not Möbius weights. Compute H₀=1 and H_j=(−x)^j−Σ_{k<j}W(j,k)(−1)^(j−k)S_(j−k)H_k. This gives H_r exactly in Z[m,x] without enumerating partitions.",
    "progress_signal": "For K₈ the gamma polynomial 5040+147518t+416724t²+85680t³ has signs −,+,−,+ at −∞,−1,−1/10,0, certifying three negative roots. At a new (r,m), report Γ and a Sturm variation difference below its square-free degree. The K₈ result supports the conjecture; it is not a counterexample."
  }
]
