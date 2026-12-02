[
  {
    "idea": "Test whether one of the eight genus-21 integrals ⟨τ_(9−j)^7 τ_(5+7j)⟩, 0 ≤ j ≤ 7, has denominator divisible by 7^8 rather than the predicted 7^7.",
    "why": "Here 2g+n−1 = 49 in the Liu–Xu n-point recursion, and the Minkowski bound allows exactly one extra factor of 7. Cyclically permuting seven marks isolates these particular integrals modulo 7.",
    "compute": "Let F(z) be the genus-21 descendant polynomial evaluated at (1,1,1,1,1,1,1,z). Compute it by the Liu–Xu recursion, grouping subsets by size and whether they contain z. Its degree is at most 68, so 69 positive integer evaluations suffice for exact interpolation. For each j compute 7^8 [z^(5+7j)]F modulo 7.",
    "progress_signal": "A nonzero residue certifies the displayed tuple for that j: after scaling by 7^8 every summand is 7-integral, nonconstant cyclic orbits contribute multiples of 7, and the dimension condition leaves exactly one fixed tuple. Eight zero residues rule out all eight candidates."
  },
  {
    "idea": "At (g,p) = (50,5), test A_m = ⟨τ_2^m τ_(148−m)⟩ for 0 ≤ m ≤ 35, looking for any exponent from 26 through 31.",
    "why": "The prediction is 25, but the Minkowski bound is 25 + ν_5(25!) = 31. Repeated τ_2 insertions test a specific source of factors of 5: the fifth-derivative term of the t_2 KdV flow has coefficient 1/240. Testing exact fractions catches an excess even if it falls short of 31.",
    "compute": "For each m put D = 150−m and linearize the t_2 KdV flow in t_D. At t_2 = 0 the background is u=x and the linear term is Σ_h ℏ^(2h)x^(D−3h)/(24^h h!(D−3h)!), summed over 0 ≤ 3h ≤ D. At x=0 extract m! times the coefficient of ℏ^100 t_2^m in the linear term. This gives ⟨τ_0² τ_D τ_2^m⟩; two string reductions and the dilaton equation recover A_m triangularly from A_(m−1) and A_(m−2), with coefficient one on A_m.",
    "progress_signal": "Report m and the reduced fraction A_m if ν_5(A_m) ≤ −26. Otherwise the maximum denominator exponent rules out this family, not genus 50."
  },
  {
    "idea": "Test the opposite failure: at (g,p) = (18,13), the third predicted factor of 13 might be absent from every admissible descendant.",
    "why": "Genus 18 is the first genus where the prediction reaches 3 for p=13. The Minkowski bound is also 3, so excess is impossible here; a deficit requires a certificate covering every tuple.",
    "compute": "Enumerate the 239943 partitions λ of 51 = 3g−3. For each, compute I_λ = ⟨∏_i τ_(λ_i+1)⟩ by exact memoized DVV, grouping repeated exponents with their labeled multiplicities. These are all admissible top-degree tuples up to permutation. Accumulate G = gcd(T_36, {T_36 I_λ}); stop early only if 13 no longer divides the running gcd.",
    "progress_signal": "A completed gcd divisible by 13 certifies a counterexample, since D_18 = T_36/G. Conversely, a single tuple with 13 not dividing T_36 I_λ certifies equality at this pair and ends the run."
  }
]
