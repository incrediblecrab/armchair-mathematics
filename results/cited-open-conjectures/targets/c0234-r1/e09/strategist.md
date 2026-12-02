[
  {
    "idea": "Test (k,q)=(28,5): a 32-circuit may be impossible because no 16-move half has the required diagonal coefficients.",
    "why": "Half-length 16 is not covered by characteristic-5 repetition or by doubling an odd matching seed. The second half need not be guessed: if A is the first 16-shear product and B closes it, then B≡A⁻¹ mod z¹⁶. Write a=A₁₁, d=A₂₂ and α=[z¹⁶]a. By the entry degree bounds, B differs from A⁻¹ only by z¹⁶ diag(β,−α). Its determinant gives β(a−αz¹⁶)=αd; evaluating at zero gives β=α. Thus a−d=αz¹⁶ is necessary, and it is sufficient by taking B=A(−z).",
    "compute": "Normalize the first upper and lower increments to 1 by independently scaling all increments of each type; this preserves closure. Enumerate the 4¹² possible 14-move prefixes C. For the last two increments x,y, the diagonal difference is C₁₁−C₂₂+zyC₁₂−zxC₂₁+z²xyC₁₁. Precompute 16-bit masks for the nonzero pairs (x,y) satisfying each coefficient equation, then intersect the masks for degrees 2,4,…,14.",
    "progress_signal": "Empty masks for every prefix certify girth greater than 32. Any surviving half h gives the explicit word (h,−h) to replay by (1)."
  },
  {
    "idea": "Test (22,8) for a characteristic-two obstruction: every candidate that passes a finite-field trace equation might still fail shear factorization.",
    "why": "The F₄ witness at half-length 13 does not descend to F₈, and doubling cannot reach 13. Write the first half as A=[[a,zb],[ze,d]] with s=z². A closing second half differs from A⁻¹ only in the two degree-13 off-diagonal coefficients. Its determinant forces e=H(b−αs⁶), where α is the leading coefficient of b and H≠0. Scaling the upper and lower increments by λ,μ sends H to Hμ/λ and α to αλ(λμ)⁶. Since gcd(13,7)=1, both can be normalized to 1 without losing any circuit.",
    "compute": "Enumerate all 7·8⁵=229376 degree-six polynomials a with a(0)=1. In F₈[s]/(a), solve y²+y=s⁻¹³ by 18-bit binary linear algebra, including every solution even when a has repeated factors. Take e to be the degree-<6 remainder of s⁶y, set b=s⁶+e and d=(1+sbe)/a, and peel A into 13 alternating nonzero shears. The congruence is exactly what makes d polynomial.",
    "progress_signal": "Record counts of solvable moduli, solution classes and complete peelings separately. Zero complete peelings after exhaustion certifies no 26-circuit; a successful half h gives (h,h) for direct replay by (1)."
  },
  {
    "idea": "Test (20,11) for failure of the six cyclic matching equations by solving for four consecutive missing weights. This is a genuine half-length-12 gap; (20,7) is already covered because 24=4(7−1).",
    "why": "For a 12-move half h, put fᵢ=1/(hᵢhᵢ₊₁), with a minus sign at the cyclic seam. If M(t) sums t^|S| times the weight product over cycle matchings S, the continuant expansion gives A₁₁−A₂₂=z¹²(∏hᵢ)M(z⁻²). The even-half argument therefore makes M=1 necessary, not merely a witness ansatz. Conversely, its top coefficient enforces the seam sign when reconstructing h.",
    "compute": "Order the weights a,b,c,d,g₁,…,g₈. Scale g₁ to 1 and rotate a globally smallest successive ratio to g₂/g₁, using the order 1,…,10. Only Σⱼ₌₁¹⁰ j⁶=1978405 fixed blocks survive the internal ratio test. For each, the six coefficients of M−1 are affine-linear in (b+c,a,d,ac,ad,bd): b and c touch no fixed edge, and ac, ad, bd are the only possible pairs among the four missing edges. Compute the coefficients by path matching recurrence, solve over F₁₁, and enforce the product identities and nonzero weights. For a singular consistent system, enumerate a,d and solve the remaining linear equations in b,c.",
    "progress_signal": "A consistent linear system counts only if its product identities hold. An empty exhaustive count certifies girth greater than 24; otherwise reconstruct h from a surviving profile and replay (h,−h) by (1)."
  }
]
