[
  {
    "idea": "A first failure may occur in a compact shape with several corners on both boundaries. Search every strict pair μ ⊆ λ with λ₁ ≤ 9, prioritizing connected shapes with 16–45 cells.",
    "why": "Ferroni–Morales–Panova checked all shapes through 15 cells. Their ideal-closure theorem implies that a smallest counterexample must have a negative linear coefficient, so one number per pair suffices.",
    "compute": "Index the 512 strict partitions by subsets of {1,…,9}, but define Z[α,β] by diagram containment, not subset inclusion of parts. Threshold ideals of a filling give Ω(λ/μ;t) = (Z^t)[μ,λ]. Compute L = log Z = Σ_{k=1}^{45} (−1)^(k−1)(Z−I)^k/k exactly. For fast multiplication by Z, sweep cells in row-major order, propagating each ideal's count to the ideal obtained by adding that cell when legal.",
    "progress_signal": "A negative L[μ,λ] is the exact coefficient [t]Ω; retain μ, λ and the strict-chain counts ((Z−I)^k)[μ,λ] as its certificate. If every entry is nonnegative, Z^t = exp(tL) certifies every coefficient for the entire λ₁ ≤ 9 window."
  },
  {
    "idea": "Test a long chain attached to a dense shifted staircase by one inequality: λ = (k+a,k,k−1,…,1), μ = (k), for 4 ≤ k ≤ 8 and 2 ≤ a ≤ 64.",
    "why": "Without the inequality joining the two rows, the count is a product with zero linear coefficient. Thus the sign of the linear term comes entirely from joining the arm to the top-right cell of the staircase. Varying a isolates that effect without changing the core.",
    "compute": "Use labels 1,…,t. Let C be the lower staircase and u its top-right cell. Conditioning on the first arm value x gives Ω(t) = Σ_{x=1}^t binom(t−x+a−1,a−1) Σ_{I ideal of C, u∉I} Ω_I(x−1) Ω_{C∖I}(t−x+1): I is exactly the set of core cells valued below x. Precompute the inner sums for all arm lengths together. C has only 2^k ideals, and reflecting C∖I across the anti-diagonal makes it a straight ideal.",
    "progress_signal": "For n = a+k(k+1)/2, the counts Ω(0),…,Ω(n) certify the polynomial. Test [t]Ω = Σ_{j=1}^n (−1)^(j−1) binom(n,j) Ω(j)/j first, then interpolate the other coefficients: this two-parameter family is not itself closed under taking ideals."
  },
  {
    "idea": "Test whether a fixed shifted end can reverse the small positive linear coefficient of a long ordinary skew strip. Take λ = (2r+3,2r+1,…,5,3,2,1), μ = (2r,2r−2,…,2), for 4 ≤ r ≤ 32.",
    "why": "The first r rows form an ordinary width-three band, each overlapping the next in two columns. Its linear coefficient is exactly (r+1)!(r−1)!/(2r+1)! by Proposition 4.1 of Ferroni–Morales–Panova. The final six cells turn the boundary back along the diagonal, so the ordinary formula supplies a sensitive control rather than a prediction.",
    "compute": "For labels 1,…,t, let F_i(a,b) count band fillings through row i with its first two entries fixed and its third summed out; F₁(a,b)=t−b+1 for a≤b. Form prefix sums S_i(y,z)=Σ_{a≤y,b≤z}F_i(a,b). A next row (x,y,z) has exactly S_i(y,z) predecessors, so sum over z≥y to iterate. For the cap, sum y·S_r(y,z)·Σ_{q=z}^t(q−y+1)(t−q+1) over 1≤y≤z≤t. Prefix and suffix sums keep each row update O(t²); reuse it for every r.",
    "progress_signal": "First recover the stated uncapped coefficient exactly to check the overlap direction. For the capped shape, interpolate from t=0,…,3r+6. Report r, the degree of any negative coefficient, its exact rational value and the count vector; a shrinking but positive coefficient is not a counterexample."
  }
]
