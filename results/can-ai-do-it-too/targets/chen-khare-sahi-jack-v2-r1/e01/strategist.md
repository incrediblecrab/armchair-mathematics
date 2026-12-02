[
  {
    "idea": "Test whether appending a zero breaks semiring membership for λ=(3,2^{r−2},1) and μ=(2^r). Try r=3,…,6, n=r+1 and 2r, σ=1, and τ=3/2 or 3.",
    "why": "In r variables, removing a common column reduces this pair to Theorem 4.9. Appending a zero preserves evaluation positivity, but the paper gives no such result for semiring membership. This family permits a cheap test of the full semiring: its upper partition has width three.",
    "compute": "Write Jν(t)=Pν(x;t)/Pν(1_n;t). In degree 2r enumerate all Schur cover differences of width at most three, and all products of a normalized column e_j/binom(n,j) with a cover difference of width at most two. These rays suffice: the target vanishes at 1_n, excluding products without differences; every nonzero generator has positive lex-leading coefficient, so products of width greater than three cannot cancel. Expand the products by Pieri and solve rational cone membership for the target.",
    "progress_signal": "A rational functional nonnegative on every listed ray and negative on the target certifies failure. Conversely, a nonnegative rational decomposition settles that parameter instance positively."
  },
  {
    "idea": "Look immediately to the right of σ=1 for a dominance cover whose normalized difference moves outside a supporting face. Start with n=3 and (k,2,0) ≽ (k,1,1), k=4,…,7.",
    "why": "Parameter motion can introduce signed coefficients immediately: the coefficient of s_(1,1,1) in monic P_(3)(x;τ) is (τ−1)(τ−2)/((τ+1)(τ+2)). That sign alone is not an obstruction, but a supporting functional can detect whether products repair it.",
    "compute": "Let D(t)=Jλ(t)−Jμ(t). Compute D(1) and D′(1) exactly by differentiating the normalized Jack coefficients. Enumerate all degree-|λ| products g of normalized Schurs and Schur cover differences. Solve the rational linear constraints L(g)≥0, L(D(1))=0, L(D′(1))=−1. Reuse the same product matrix for every cover of that degree.",
    "progress_signal": "For a feasible L, try τ=1+2^(−j) until L(D(τ)) is an explicit negative rational; the derivative guarantees termination. Report that finite τ and the verified product inequalities, not just the derivative."
  },
  {
    "idea": "Seek a multiplicative separator for σ=0, τ=1 using a conjugate pair of variables rather than a point in the positive orthant.",
    "why": "Sra’s inequality rules out a negative Schur difference on the positive orthant. But a conjugation-invariant tuple still evaluates symmetric polynomials to real numbers. If it preserves every Muirhead generator through degree d, it preserves every degree-d generator product.",
    "compute": "In n=4 use x=(A,B,1+i√h,1−i√h), with (A,B)=(3,2),(2,1/2),(1/2,1/4). Its elementary generating polynomial is (1+Az)(1+Bz)((1+z)^2+hz²), so all tests are in Q[h]. For d=6,…,9 compute normalized monomials and their cover differences through degree d, and normalized Schur cover differences in degree d. Isolate their real roots on 0<h<4 and test a rational point in each sign interval.",
    "progress_signal": "A rational h where all source generators are nonnegative but one Schur cover difference is strictly negative gives an exact evaluation certificate. Homogeneity makes checks above the target degree unnecessary."
  }
]
