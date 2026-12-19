[
  {
    "idea": "Search compact shapes with at least three minimal cells, three maximal cells, and two surviving diagonal cells. A seed is λ=(8,6,5,3,1), μ=(5,2).",
    "why": "Several corners on both boundaries give many competing chains of intermediate shapes. Their contributions to the linear coefficient alternate in sign. Testing that coefficient across all subintervals also detects whether any higher coefficient can be negative.",
    "compute": "Index the 512 strict partitions with largest part at most 9, including the empty partition. Set Z[μ,λ]=1 if μ⊆λ and 0 otherwise. Thresholding a filling gives a chain of ideals, so its count with t allowed values is (Z^t)[μ,λ]. For m=|λ|−|μ|>0 compute c_k=((Z−I)^k)[μ,λ] and [t]=Σ_{k=1}^m (−1)^(k−1)c_k/k. Apply Z by ideal prefix sums in row-major cell order rather than dense matrix multiplication.",
    "progress_signal": "A negative sum gives a certificate consisting of λ, μ, and the integer vector (c₁,…,c_m). If every interval passes, all coefficients are nonnegative throughout this container: Z^t=exp(t log Z), and the sums tested are precisely the off-diagonal entries of log Z."
  },
  {
    "idea": "Attach a long row to a shifted core by one inequality. Take C=(6,4,2), (7,4,3,1), or (8,5,3,1); put b=C₁, λ=(b+L,C₁,C₂,…), μ=(b), and vary L from 2 to 96.",
    "why": "The new row meets the core only in column b+1. Without that inequality the count is a product with zero linear coefficient. Thus a positive linear coefficient in the count of forbidden fillings would make the desired coefficient negative.",
    "compute": "Let H_t(y) count core fillings whose top-right cell has value y. Tabulate it by forward and backward counts of ideal chains, recording the step when that cell enters. For every arm length reuse the same table: F_L(t)=Σ_y H_t(y)[binom(t+L−1,L)−binom(t+L−y−2,L)]. The subtraction excludes exactly the rows whose first entry exceeds y. Use F_L(0)=0 and integer counts at t=1,…,|C|+L for exact interpolation.",
    "progress_signal": "Track the linear coefficient of the subtracted term as L increases, but check every interpolated coefficient. A hit is certified by C, L, the integer count vector, and the negative rational coefficient it yields."
  },
  {
    "idea": "Trim both ends of a large shifted staircase. From (N,N−1,…,2,1) form λ by dropping part 1 and changing part 2 to 1; take μ=(1) or (2), for N=4,…,32.",
    "why": "The two deleted outer cells are successive unique maxima; the cells of μ are successive unique minima. Deleting either kind of extremum applies the backward difference ΔF(t)=F(t)−F(t−1). These dense skew shapes therefore test a third or fourth difference of a positive product, without enumerating their ideals.",
    "compute": "Reflecting staircase fillings across the diagonal gives symmetric plane partitions, so the symmetric box formula gives F_N(t)=∏_{1≤i≤j≤N}(t+i+j−2)/(i+j−1). Set r=2+|μ|. Expand the integer polynomial Σ_{s=0}^r (−1)^s binom(r,s)∏_{i≤j}(t+i+j−2−s), with the same index range. Its coefficients have exactly the signs of those of Δ^r F_N.",
    "progress_signal": "At N=3, μ=(2), the two surviving cells are incomparable, so the normalized fourth difference must be t². Beyond this check, a negative integer coefficient certifies failure with just N, μ, its degree, and its value over the common positive denominator ∏_{i≤j}(i+j−1)."
  }
]
