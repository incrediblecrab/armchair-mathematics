[
  {
    "idea": "Search for a small counterexample with several corners on both boundaries. Prioritize connected shapes where both λ and μ have at least two successive-part drops of size ≥2 and at least two diagonal cells survive.",
    "why": "It suffices to search for a negative linear coefficient. On the strict partitions with largest part ≤N, let Z[α,β] be 1 if α⊆β and 0 otherwise. A filling with t labels is a multichain of sublevel ideals, so its count is Z^t[μ,λ]. Since Z^t=exp(t log Z), a negative coefficient of any degree requires a negative entry of log Z on some subinterval.",
    "compute": "Take N=9 (512 partitions). For each μ compute c_k(λ)=(Z−I)^k[μ,λ] by repeated strict-containment sums, stopping at k=|λ|−|μ|. Compute L[μ,λ]=Σ_{k≥1}(−1)^(k−1)c_k(λ)/k exactly. Check all intervals, not just the prioritized ones.",
    "progress_signal": "A negative L is certified by λ, μ and the integer vector (c_k). If every L is nonnegative, the exponential identity certifies every coefficient for every shape with λ₁≤9."
  },
  {
    "idea": "Test a long chain attached to a shifted straight shape by one comparison: λ=(b+a,b,b−2,b−4), μ=(b), for 6≤b≤9 and 1≤a≤64.",
    "why": "The top row is a chain of length a. Its first cell lies directly above the top-right cell c of the lower shape B=(b,b−2,b−4). This is the only edge joining the pieces. Both pieces separately have nonnegative coefficients; varying a isolates the effect of this one inequality.",
    "compute": "Write Ω_P(t) for the weak-filling count with labels 1,…,t. Condition on the first chain label h. The count is Σ_{h=1}^t binom(t−h+a−1,a−1) H_t(h), where H_t(h) counts B-fillings with c≥h. Compute H_t(h)=Σ_I Ω_I(h−1)Ω_{B\\I}(t−h+1) over order ideals I of B not containing c: I is exactly the set labeled below h. Reuse these tables across all a. Interpolate exactly at t=0,…,m, where m=a+3b−6.",
    "progress_signal": "Record the first arm length giving a negative monomial coefficient, its degree, and the m+1 integer counts certifying it. Removing the joining inequality gives the known-positive product as a control."
  },
  {
    "idea": "Test dense four-row shapes with three surviving diagonal cells: λ=(2s+6,2s+4+e,2s+2,2s), μ=(s), for 3≤s≤10 and e∈{−1,0,1}.",
    "why": "Unlike the single-edge family, the top two rows overlap in at least s+4 columns. Moving one outer corner changes which row interleavings are possible. The linear coefficient gives an exact way to test whether odd-descent interleavings outweigh even ones.",
    "compute": "Label cells in row-major order. Compute the linear-extension descent histogram A_d by dynamic programming on the four filled row-prefix lengths and the last row used. Append any cell whose left and upper predecessors are filled; a descent occurs exactly when the new row index is smaller. For m=|λ|−|μ|, the exact filling polynomial is Σ_d A_d binom(t+m−1−d,m), by sorting cells by filling value and breaking ties by label.",
    "progress_signal": "Compare Σ_{d odd} A_d/binom(m−1,d) with the even sum. If the odd sum is larger, (even−odd)/m is the certified negative linear coefficient. If not, expand the same histogram to check higher degrees without another enumeration."
  }
]
