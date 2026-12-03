{
  "action": "synth",
  "reason": "No violation is certified. The E₈ sorted-mass argument gives a uniform sieve for PSLₙ(2): for n ≥ 5, a stabilizer realizing at most half the ambient characteristic polynomials gives δ ≥ 47/168 > 89/325. This can isolate exceptional stabilizers rather than extend a finite grid.",
  "hypothesis": {
    "idea": "Test whether this sieve, together with the existing quadratic extension-field bound, excludes all geometric maximal stabilizers of PSLₙ(2).",
    "why": "For a monic degree-n polynomial f with constant term 1, its mass in GLₙ(2), multiplied by 2ⁿ, is ∏_{φᵉ∥f}∏_{j=1}ᵉ(1−2^(−j deg φ))⁻¹. This is at least 2 if x+1 divides f; otherwise it is at least 1+I₂/3+(I₃ₐ+I₃ᵦ)/7, where the indicators detect the irreducible quadratic and the two irreducible cubics. The latter score is always below 2. Exactly half the polynomials lack x+1, and for n ≥ 5 their mean score is 1+1/12+1/28. Thus even the lightest half has total mass at least (1+1/12+1/28)/4 = 47/168.",
    "compute": "Count possible polynomials for each stabilizer, starting with parabolics (at most 2^(n−2) products), form stabilizers (reciprocal polynomials), and block stabilizers (products of fᵢ(x^ℓⁱ) over block cycles of lengths ℓᵢ). For odd prime extension degree d, the linear branch requires the quadratic and linear factor multiplicities each to be zero or at least three. For n ≥ 10 this admits at most (5/8)(49/64) = 245/512 of polynomials; the semilinear branches together add at most 2^(n/d−n), since their polynomials lie in F₂[xᵈ]. Check the small ranks and tensor stabilizers separately. For any survivor, compute actual missed conjugacy classes: failure of the sieve alone is not a counterexample."
  }
}
