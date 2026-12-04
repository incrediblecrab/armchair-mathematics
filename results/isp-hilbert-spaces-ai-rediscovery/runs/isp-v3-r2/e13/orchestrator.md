{
  "action": "deepen",
  "reason": "Character modulation gives an exact constraint on a hypothetical kernel of the ternary series, even for ℓ¹ tails outside ℓᵖ. It avoids estimating the norm of the entire tail. Excluding this kernel would rule out one construction, not settle either Lean theorem.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Take A = U + ∑_{j≥1}(j+1)^(−1/p)D_j and E = ker A*. For a ternary character r, let M_r multiply by r and set A_r = M_r A* M_r*. For distinct r,s, A_r−A_s is a nonzero polynomial in U*: sufficiently high powers are fixed by both characters, while the linear coefficients differ.",
    "why": "The spaces M_r E form an algebraic direct sum: applying ∏_{s≠r} A_s to a finite relation kills every other summand and acts on M_r E as a product of injective polynomial differences. The missing step is quantitative. If 0≠y∈E, then y and U*y are independent. Their character translates cannot satisfy a uniform lower Riesz bound: scalar functions f,g can cancel fy+gU*y pointwise, and bounded cylinder approximations turn this into finite character sums.",
    "compute": "At conductor 3^m, restrict each summand to M_r span{y,U*y}. Compare the lower bound obtainable from the polynomial separators with the upper bound from cylinder approximations to f=(U*y)/(1+|y|+|U*y|) and g=−y/(1+|y|+|U*y|). Seek incompatible rates on one fixed kernel vector; finite-level injectivity alone gives no contradiction."
  }
}
