[
  {
    "idea": "Search compact shapes with several diagonal cells, at least two minima and two maxima, and every cover edge in a 2-by-2 square. A seed is λ=(8,7,5,4,3,2), μ=(4,2,1).",
    "why": "These shapes are neither straight nor dual to straight, and no single edge separates them into simpler pieces. The linear coefficient is enough to search: a negative coefficient in any degree forces a negative linear coefficient on some subinterval.",
    "compute": "For n=8 then 9, index a matrix N by all strict partitions with largest part at most n, including ∅. Set N[α,β]=1 if α is properly contained in β, and 0 otherwise. Threshold sets of a filling give Ω_{μ,λ}(t)=((I+N)^t)[μ,λ]. Compute L=Σ_{k=1}^{n(n+1)/2} (-1)^(k-1) N^k/k exactly. Apply N to each row vector as an ideal-lattice zeta transform minus the identity, rather than multiplying dense matrices.",
    "progress_signal": "A negative L[μ,λ] is the exact coefficient [t]Ω for that pair; retain the strict-chain counts N^k[μ,λ] as its certificate. If the entire L is nonnegative, exp(tL) certifies every coefficient for every pair with λ₁≤n, not just the seed family."
  },
  {
    "idea": "Attach a long horizontal chain to a shifted staircase through one comparison: λ=(r+a,r,r-1,…,1), μ=(r), with 3≤r≤6 and 2≤a≤100.",
    "why": "Only the first cell of the new row touches the staircase, immediately above the rightmost cell y of its top row. Deleting that comparison gives a product divisible by t², so the entire linear coefficient comes from this one constraint.",
    "compute": "Let q_s(t) count staircase fillings on 0,…,t-1 with y=s. Compute these by threshold-chain DP on the staircase's 2^r ideals, recording when y enters. Put B_a(u)=binom(u+a-1,a). Then F(t)=Σ_s q_s(t)(B_a(t)-B_a(t-1-s)): the subtracted rows are exactly those whose first entry exceeds s. Reuse q_s(t) for every a. With d=a+r(r+1)/2, compute [t]F=Σ_{k=1}^d (-1)^(k-1) binom(d,k)F(k)/k.",
    "progress_signal": "Report r, a, the integer counts F(1),…,F(d), and the exact signed sum if it is negative. If no linear coefficient fails, the same counts and F(0)=0 determine every higher coefficient without further enumeration."
  },
  {
    "idea": "Test a long three-cell-wide band ending in a shifted cap: λ=(2m+4,2m+2,…,6,4,3,2,1), μ=(2m+1,2m-1,…,3), for 3≤m≤30.",
    "why": "The band alone is ordinary skew and the cap alone is shifted straight, both positive cases in the paper. Unlike the single-edge attachment, every interface here shares two columns. Increasing m tests whether repeated pairs of column inequalities can produce a sign change.",
    "compute": "For each t=1,…,100, initialize A(v,w) by counting fillings of the (4,3,2,1) cap whose top row ends in v,w, using row DP. Prepend a band row a≤b≤c. Its only column constraints are a≤v and b≤w, so for 0≤b≤c<t the new table is A'(b,c)=Σ_{a=0}^b Σ_{v≥a,w≥b} A(v,w). Two-dimensional suffix sums cost O(t²) per added row. After each row, sum the table to get F_m(t), reusing the calculation across m.",
    "progress_signal": "For each m, interpolate exactly from F_m(0)=0 and F_m(1),…,F_m(3m+10), since 3m+10 is the cell count. Report the first failing m, exponent, negative rational coefficient, and interpolation values; if none fails, the full stated parameter range is certified nonnegative."
  }
]
