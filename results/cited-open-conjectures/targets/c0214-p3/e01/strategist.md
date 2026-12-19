[
  {
    "idea": "Search compact shapes with several corners on both boundaries. Start with λ/μ = (8,6,5,3,2)/(4,2): the row starts decrease twice before reaching the diagonal, the row ends decrease twice, and every adjacent pair of rows overlaps in at least two cells.",
    "why": "The smallest counterexample under interval containment must have a negative linear coefficient. For the inclusion matrix Z of strict partitions inside a staircase, Ω_{μ,λ}(t) = |ShPP_{λ/μ}(t−1)| = (Z^t)_{μ,λ}, since the sublevel sets of a filling form a chain of intermediate diagrams. Thus [t^k]Ω_{μ,λ} = ((log Z)^k)_{μ,λ}/k!; a negative higher coefficient requires a negative entry of log Z on a smaller interval.",
    "compute": "Use all 256 strict partitions inside (8,7,…,1). For each μ compute C_j(μ,λ) = ((Z−I)^j)_{μ,λ} for j = 1,…,36 by repeated sums over proper subideals. Test the integer  lcm(1,…,36) · Σ_j (−1)^(j−1) C_j/j, prioritizing the multi-corner shapes but retaining all intervals.",
    "progress_signal": "A negative integer certifies the pair: publish μ, λ and its strict-chain counts C_j. If every entry is nonnegative, the matrix exponential certifies every monomial coefficient for every shape in the staircase, not just the linear coefficients tested."
  },
  {
    "idea": "Test whether one arbitrarily long top row can produce a failure invisible in small staircases. Take λ = (6+m,5,b,c), with (b,c) in {(3,2),(4,2),(4,3)}, and μ = (u,v), with u in {3,4} and v in {1,2}.",
    "why": "Increasing m adds a chain incomparable with the lower rows. The degree grows without bound, but the number of cells outside a longest chain stays at most 11. This makes the sign of the linear coefficient testable for every integer m, rather than just for sampled arm lengths.",
    "compute": "Write Ω_m for the target polynomial and (z)_j for a rising factorial. For m≥11 the height is h=m+6−u and s=|λ/μ|−h=5−v+b+c. Order-polynomial reciprocity gives roots 0,−1,…,1−h, so Q=Ω_m/(t)_h has degree s. For k=1,…,s+1, count core fillings with labels 1,…,k by their value x at (1,6); each extends in binom(m+k−x,k−x) ways. Interpolating Q at zero gives [t]Ω_m = Σ_k (−1)^(k−1) binom(s+1,k)(k−1)! Ω_m(k)/(h)_k.",
    "progress_signal": "Multiplying that sum by the positive denominator (h)_{s+1} gives a polynomial in m of degree at most s. Isolate its real roots exactly and test the sign on integer arguments; check m=0,…,10 separately. A negative value gives an explicit arm length and rational coefficient. Otherwise the entire family is excluded as a source of negative linear coefficients."
  },
  {
    "idea": "Join two positive shapes by a single comparison. For 2≤r,w≤5 with r≠w and 3≤s≤7, put c=r+s, λ=(c+w−1,…,s+w,s,…,1), μ=(c−1,…,s). The upper block is an r-by-w rectangle and the lower block is a shifted staircase.",
    "why": "Without the joining edge the polynomial is a product with zero linear coefficient. The sole extra condition is x≤y, where x is the rectangle's bottom-left entry at (r,c) and y is the staircase's top-right entry at (r+1,c). Thus the sign of the connected shape's linear term comes entirely from the fillings this one comparison excludes.",
    "compute": "For labels 1,…,t, tabulate the rectangle counts A_x(t) and staircase counts B_y(t) conditional on the marked entry, using order-ideal DP on each block separately. There are at most binom(10,5)=252 rectangle ideals and 2^7=128 staircase ideals. Compute Ω(t)=Σ_y B_y(t) Σ_{x≤y} A_x(t) for t=1,…,d, where d=rw+s(s+1)/2, and interpolate over the rationals using Ω(0)=0.",
    "progress_signal": "A positive linear coefficient in the excluded count Σ_{x>y} A_x B_y certifies a negative linear coefficient in Ω. Also inspect every coefficient of the interpolant: the parameters, the d+1 integer counts, and any negative monomial coefficient form a reproducible certificate."
  }
]
