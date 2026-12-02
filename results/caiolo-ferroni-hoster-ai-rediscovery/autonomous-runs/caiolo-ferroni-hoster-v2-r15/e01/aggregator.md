[
  {
    "idea": "Start with a projective geometry plus a line: truncate PG(5,q) ⊕ U(2,m+1) to rank 7, then test the untruncated PG(6,q) ⊕ U(2,m+1), for prime powers q and integers m ≥ 2.",
    "why": "Both families have four zeros coalescing at −1 in a large-parameter limit. The rank-7 case is the cheaper first test: its gamma polynomial is cubic and its discriminant has degree at most four in m. The limiting collision is not a counterexample.",
    "compute": "Use the same exact inversion throughout: if N_uv counts type-u subflats in a fixed type-v flat and d is their rank gap, set T_uv=N_uv(−1)^d(1+x+⋯+x^d) and B_uv=N_uv(−x)^d, zero for impossible pairs. Then H*=(T⁻¹B)_{bottom,top}, since before grouping T is −B times the reduced twisted kernel. Here N is a product of Gaussian subspace counts and line counts; the only nontrivial line count is m+1. For a truncated top use ambient dimensions for counts but truncated rank for d. Extract G from H*=(1+x)^(r−1)G(x/(1+x)^2). The same rank-7 calculation also tests the one-rank truncation of PG(3,q) ⊕ PG(3,s) by replacing the line counts with Gaussian counts.",
    "progress_signal": "For fixed q, isolate the negative intervals of the rank-7 discriminant in m and test for an admissible integer. At rank 9 use a Sturm count on G/gcd(G,G′): fewer distinct negative roots than its degree certifies failure. Report the finite parameters and exact G; none is supplied by the proposals."
  },
  {
    "idea": "Add m free points to PG(r−1,q), first for r=6 and then r=7, by truncating its direct sum with m free elements back to rank r.",
    "why": "The unperturbed normalized polynomial tends to (1+x)^(r−1). The constant-term contributions identify where the perturbation competes with the geometry: test m on the scales q, q², …, q^(r−1), rather than just testing small m.",
    "compute": "Proper types are (i,j), i+j<r. The count of (a,b) below (i,j) is Gaussian_q(i,a)·binom(j,b); below the top it is Gaussian_q(r,a)·binom(m,b). Use grouped inversion to obtain the gamma quadratic or cubic. Each coefficient has degree at most r−1 in m, so the discriminant has degree at most 10 or 24, respectively.",
    "progress_signal": "At each fixed q, exact sign isolation in m decides all positive integer sizes, including those between the proposed scales. A finite (r,q,m), its gamma polynomial, and a negative discriminant in its actual degree certify failure."
  },
  {
    "idea": "Test projective pencil restrictions together: retain k directions of a projection onto F_p², either keeping or deleting the projective points in its kernel.",
    "why": "This merges the deleted-hyperplane and selected-direction proposals without conflating the two kernel choices. Every flag count is affine in k. At rank 6, at most four discriminant evaluations decide all 2 ≤ k ≤ p+1 for a given ambient dimension and prime p.",
    "compute": "Use rank 6 in ambient dimension n≥6 with kernel retained, n=6 with kernel deleted, and rank 7 at n=7 with kernel retained. Descend from (n,2), recording (dimension,image dimension). A step (d,s)→(e,t) has weight Gaussian_p(d−s,e−t)·p^[t(d−s−e+t)], multiplied by k exactly for 2→1; omit infeasible steps and positive-dimensional t=0 states if deleting the kernel. Sum products to get each proper-rank flag count f(J), with f(∅)=1. For this and the other flag tests, put β(J)=Σ_{I⊆J}(−1)^(|J|−|I|)f(I). Theorem 4.9 gives [z^j]G as the sum of β([r−1] minus S) over nonconsecutive j-subsets S of [r−2].",
    "progress_signal": "At rank 6 minimize Δ=g₁²−4g₀g₂ over integer k: check endpoints and, for an interior convex vertex, its two neighboring integers. At rank 7 isolate the sign of the cubic discriminant, of degree at most four in k. A negative value must occur at an admissible integer, not just between integers."
  },
  {
    "idea": "Take the matroid two-sum PG(2,q) ⊕₂ PG(3,s) at a marked point, allowing independent prime powers q and s.",
    "why": "Only 23 flat types are needed for a rank-6 discriminant, yet the incidences on the two sides vary independently. The proposed common-characteristic construction with the intersection point deleted is a subfamily, not a separate search.",
    "compute": "A type (i,j,e) records the two vector dimensions and common marked-point membership; its rank is i+j−e. Omit (1,1,1) after deletion. For a child of dimension k inside a parent of dimension n on one side, the counts for (parent bit,child bit)=00,01,10,11 are Gaussian_Q(n,k), 0, Q^k·Gaussian_Q(n−1,k), Gaussian_Q(n−1,k−1). Multiply the two side counts and invert modulo x³. From h_i=[x^i]H*, obtain G=h₀+(h₁−5h₀)z+(h₂−3h₁+5h₀)z².",
    "progress_signal": "Compute Δ(q,s)=disc(G) symbolically. For fixed q, isolate negative intervals in s and check for a prime power. Only an evaluated negative Δ at such a pair is a counterexample."
  },
  {
    "idea": "Delete one flat from PG(n−1,q) and truncate to rank 6: retain all points outside a k-dimensional vector subspace, 1 ≤ k < n and n ≥ 6.",
    "why": "This is the cheapest search along unbounded ambient-dimension ranges: at fixed q and codimension c=n−k, a polynomial of degree at most 10 decides the whole range. Skip parameters already tested as pencil restrictions.",
    "compute": "For nonempty J={s₁<⋯<s_l}⊆[5], f(J)=(Gaussian_q(n,s₁)−Gaussian_q(k,s₁)) times the product of Gaussian_q(n−sᵢ₋₁,sᵢ−sᵢ₋₁) for i=2,…,l. Only the smallest subspace must be checked against the deleted flat. Apply the flag transform to get Δ=g₁²−4g₀g₂. At fixed q,c each f(J) is a polynomial of degree at most max(J) in Q=q^n.",
    "progress_signal": "Isolate the negative intervals of Δ in Q exactly. An interval containing an admissible power q^n gives an explicit parameter to certify; no such power rules out the entire (q,c) ray."
  },
  {
    "idea": "Test the rank-7 Vámos-type family on four blocks of independently variable sizes m_A,m_B,m_C,m_D ≥ 3.",
    "why": "Five block pairs have rank 5 while the exceptional pair CD has rank 6. This is a different source of flag imbalance from projective point counts, and just 81 exact evaluations determine the gamma cubic for all four sizes.",
    "compute": "Use block polymatroid ranks h(∅)=0, h(singleton)=3, h(CD)=6, h(other pair)=5, and h=7 on larger label sets. For block counts u set R(u)=min_J(h(J)+Σ_{i∉J}u_i). Enumerate u_i∈{0,1,2,m_i}, retaining types where adding any available point raises R. The count below a fixed type v is ∏binom(v_i,u_i) for u≤v. Compute G by grouped inversion and interpolate on {3,4,5}⁴: once a descending chain leaves a full block it retains at most two of its points.",
    "progress_signal": "Search the resulting exact discriminant for uneven integer block sizes. Report a tuple, the specialized cubic, and its negative discriminant; a negative value at nonintegral block sizes does not count."
  },
  {
    "idea": "Truncate to rank 6 the union of two projective geometries sharing an entire projective line over F_q.",
    "why": "Unlike the point-deleted two-sum, mixed flags can retain zero, one, or two common vector dimensions. The quadratic test still uses at most 46 proper types, independent of the side dimensions.",
    "compute": "Take all projective points of C⊕A and C⊕B, with dimensions 2,a,b for C,A,B and a,b≥2. A type (h,i,j) records common dimension and the two dimensions modulo the common part; rank is h+i+j. Its number of (d,u,v) subflats is Gaussian_q(h,d)·Gaussian_q(i,u)·Gaussian_q(j,v)·q^[(h−d)(u+v)]. Use ambient type (2,a,b) for counts below the top, retaining only proper ranks through 5. Compute the gamma quadratic.",
    "progress_signal": "At fixed a,b, isolate negative intervals of its discriminant in q. Check for prime powers before expanding to larger side dimensions."
  },
  {
    "idea": "Use one rank-7 block-chain calculation for three truncation families: U(4,m) ⊕ U(5,n), repeated equal-sized uniform lines, and two branches of uniform lines capped at ranks 4 and 5.",
    "why": "These vary block size, block count, and branch saturation separately. Start with the two uniform blocks: only a 4-by-5 interpolation grid is needed. The four-parameter branch model is the more expensive extension.",
    "compute": "Count weak flat chains at prescribed rank vectors. Direct sum convolves these counts over coordinatewise rank-vector splits; truncation to c removes trailing c entries, since the new top is unique. In U(k,N), a step a→b has binom(N−a,b−a) choices for b<k and one for b=k. In repeated line factors a chain chooses one of n points exactly once if it visits rank 1. Only six lines can be active below the overall top, or three and four below the respective branch tops. Transform the resulting 64 flag counts to G.",
    "progress_signal": "For the two-block model interpolate G on m=5,…,8 and n=6,…,10, using its bidegree bound (3,4). Test integer parameters by exact discriminants, then apply the same test to repeated lines and asymmetric branches."
  },
  {
    "idea": "Truncate to rank 7 a rational point configuration on a+b lines through one tip, with p peripheral points on each of a lines and q on each of b lines.",
    "why": "Changing p relative to q changes flags avoiding the tip without changing the multiplicities of extensions between flats containing it. The calculation uses at most 50 types even for very large line sizes.",
    "compute": "Use the tip e₀ and points e_i+j e₀ for j=1,…,p or 1,…,q, with a,b≥1, a+b≥7 and 2≤p<q. Proper type A_ij chooses one point on each of i small and j large lines; C_ij contains the tip and those whole lines. Their ranks are i+j and 1+i+j. For an extension to indices (s,t), set B=binom(a−i,s−i)binom(b−j,t−j). Counts are Bp^(s−i)q^(t−j) for A→A, B for A→C or C→C, and zero for C→A. Sum along rank-selected chains and compute the gamma cubic.",
    "progress_signal": "Test imbalanced line sizes and counts using exact cubic discriminants. A negative value with its integer tuple and cubic certifies failure without enumerating the represented points."
  },
  {
    "idea": "Search graphic matroids of mixed theta graphs: join two poles by m paths of length 2 and n paths of length 3, with m,n≥2.",
    "why": "At fixed rank 1+m+2n, the path mix changes circuit overlap. There are only quadratically many quotient states, although polynomial degree grows with rank, making this more costly than the fixed-rank tests.",
    "compute": "Write T(e,a,b) for the path counts with direct-edge bit e, and W(a,b) for a bouquet of edges and triangles. Set S=(2+u)^a(3+3u+v)^b, B=(1+u)^a(1+3u+v)^b, D=(1−e)u^a(3u+v)^b. Coefficients of u^i v^j in D,S−D,B−D count quotients T(0,i,j), T(1,i,j), W(i,j); from W use B for W quotients. With multiplicities N_sj, compute H_s=(−x)^r−Σ_{d>0}N_sj(−1)^d(1+x+⋯+x^d)H_j, d=r−rank(j), starting at H=1.",
    "progress_signal": "Check H(0)=2^m·3^n−2^n for the target without a direct edge. For Q=H/gcd(H,H′), a Sturm variation difference V(−∞)−V(0)<deg Q gives an exact certificate at the specified path counts."
  },
  {
    "idea": "Search the distinct two-hub graphic family K_{2,a+2b} with a matching of size b added in the larger part, a,b≥1.",
    "why": "Replacing two isolated peripheral vertices by a matched pair preserves rank but adds two triangles. This tests a circuit pattern absent from the mixed theta graphs while reusing their quotient recurrence.",
    "compute": "Use states N,E,U for two nonadjacent hubs, two adjacent hubs, or one hub. Put P_k=(z+k)^a(w+(2k+1)z+k²)^b and B=z^a(w+z)^b. The transitions N→N,N→E,N→U,E→E,E→U,U→U have generating polynomials B,P₂−B,P₁−B,P₂,P₁,P₁, respectively. Coefficient [z^i w^j] counts quotients with i isolated peripheral vertices and j peripheral edges. Apply the preceding quotient recurrence with rank a+2b+(number of hubs)−1.",
    "progress_signal": "Check H_N(0)=2^a·6^b−2^b. Report a,b, the exact polynomial, and a square-free Sturm count strictly below its degree; numerical roots alone do not decide the test."
  }
]
