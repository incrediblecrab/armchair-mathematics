{
  "action": "deepen",
  "reason": "The untested tail can be certified by univariate polynomials in the total column gap. This gives a computable cutoff without the crude absolute-coefficient bound and leaves only actual minors to check below it.",
  "hypothesis": {
    "idea": "Certify the entire rank-7, d=25 layer, starting with p=12, by expressing its Vandermonde quotient F as a weighted average on each fixed-total-gap simplex.",
    "why": "Write g₁=j₁, gᵢ=jᵢ−jᵢ₋₁−1, N=Σgᵢ, and m=2(d−21)=8. In the Newton expansion F(g)=Σ A_α binom(g,α), every A_β with |β|=m is strictly positive: the known leading form contains c(Σgᵢ)^m from j₇ alone, and its other terms have nonnegative coefficients. This guarantees termination of the tail test.",
    "compute": "Recover A_α=Δ^αF(0) exactly. For each |β|=m form W_β(N)=Σ_{α≤β} A_α binom(β,α) binom(N,|α|)/binom(m,|α|), using componentwise multi-binomials. Vandermonde's identity gives F(g)=Σ_{|β|=m} binom(g,β) W_β(N)/binom(N,m) for N≥m. Each W_β has positive leading coefficient. Starting at N₀=m, find a cutoff where every W_β and its forward differences through order m are nonnegative; this certifies all N≥N₀. Check every gap vector with N<N₀ directly, reusing prior values, then repeat for p=0,…,11. Only a negative F(g) is a candidate: verify it by extracting [x^(ΣI+ΣJ−25) a^(25−p)b^p] from the original determinant."
  }
}
