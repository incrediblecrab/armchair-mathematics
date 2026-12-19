[
  {
    "idea": "Test two-row rectangles μ=(r,r) at m=r+1 for r=7,8,9, targeting λ=(2^b,1^(2r−2b)) with 2≤b≤r. Every target has at least seven rows, so three-variable extraction misses it.",
    "why": "Macdonald duality turns this into a sum from Theorem 5.1 with alternating signs. For μ′=(2^r) at swapped parameters (q^(−m),q), each of the bottom p first-column cells contributes 1−q^(−i) in row i. After normalization the p-th summand has sign (−1)^p, with no zero factor.",
    "compute": "Set A=1+q+⋯+q^(m−1). Duality gives F_m=q^(mr) J_(2^r)[AX;q^(−m),q]/(1−q)^(2r). Insert the cell products of Theorem 5.1, then apply Schur conjugation in X: e_a[AX] becomes h_a[AX], and λ becomes (2r−b,b). In two variables the coefficient of x^i y^(a−i) in h_a[A(x+y)] is the product of Gaussian binomials [m+i−1 choose i]_q [m+a−i−1 choose a−i]_q. Multiply the two h factors and extract x^(2r−b+1)y^b after multiplying by x−y.",
    "progress_signal": "Compute the resulting integer polynomial for each (r,b). A negative degree coefficient in the full alternating sum certifies failure; a negative odd-p contribution alone does not."
  },
  {
    "idea": "Test μ=(3h,2h,h), m=h, and λ=(3h−2,2h,h,2) for h=4,5,6. This moves two boxes across three row boundaries without making the integral prefactor vanish.",
    "why": "Several dominance paths contribute to this one off-diagonal coefficient, but the entire interval [λ,μ] has at most 27 partitions: each of the first three prefix sums can lose only 0, 1, or 2. Thus sizes 24, 30, and 36 are accessible without a full Schur expansion.",
    "compute": "Use the triangular recurrence for the four-variable Macdonald operator Df=Σ_i (∏_{j≠i}(t x_i−x_j)/(x_i−x_j)) f(x_1,…,q x_i,…,x_4), retaining only the interval. Specialization at t=q^(−h) is safe here: the eigenvalue of μ is 4, while Σ_i q^(ν_i−h(4−i)) equals 4 only for ν=μ. Multiply the monic eigenvector by (1.1) and q^(Bm), extract x^(λ+δ) after multiplication by the Vandermonde with δ=(3,2,1,0), and divide exactly by (q−1)^(6h).",
    "progress_signal": "A negative integer at a specific degree gives (μ,−h,λ,d). The same scalar can be checked directly from (2.5) using four absolute letters and the same Vandermonde extraction."
  },
  {
    "idea": "For μ=(4,4,3,2,1), test every width-three λ≤μ and 2≤m≤12 in the first degree band m≤d<2m where plethystic subtraction can affect the sign.",
    "why": "Write G_j=ω([T^j]H̃_μ(X;q,T)), where ω conjugates Schur shapes. Equation (1.4) gives (1−q)^14 F_m ≡ G_0+q^m(G_1−p_1∂G_0/∂p_1) modulo q^(2m). The subtraction is explicit: removing and adding a corner can bring weight from several neighboring shapes into a target with little G_0 weight.",
    "compute": "Use (2.3) only for maj=0 and maj=1. The former fillings have weakly decreasing columns from bottom to top; the latter have exactly one descent, at a column top. Before applying ω, three letters suffice for [s_(λ′)] of the maj=1 layer, and four suffice for every maj=0 neighbor reached by removing and adding one corner. Extract these Schur coefficients by Vandermonde, then convolve the displayed signed numerator with [q^u](1−q)^(−14)=binom(u+13,13). Reuse both layers for every m.",
    "progress_signal": "A negative convolved coefficient is already exact: omitted layers start at degree 2m. If none is negative, the whole specified band is excluded, not just the sampled shapes at q=1."
  }
]
