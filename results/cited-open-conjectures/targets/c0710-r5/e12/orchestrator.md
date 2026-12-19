{
  "action": "deepen",
  "reason": "Target ten-prime steps at N=57. Deleting two sign coordinates forces a projected collision. When both deleted powers switch sides together, the earlier size bound stalls, but the discriminant gives a difference of squares with a known right-hand side.",
  "hypothesis": {
    "idea": "Every projected collision for a ten-prime step can be reconstructed by a finite exact search, without a cutoff on the step or the roots.",
    "why": "Delete the two smallest full prime powers of q/c², and call the larger x. Write the colliding splits as (UP,VC) and (VP,UC), so PC≥x⁸. If the two powers switch in opposite directions, max(U,V)=x. For A=V²k₂²−U²k₁² and D=U²l₂²−V²l₁², divisibility gives x⁸≤PC≤|AD|≤(56x)⁴, hence x≤56. If A or D vanishes, coprimality also gives U,V≤56. If one power switches, or both switch together, orient so V=1 and U=R; the discriminant then has square leading coefficient as a polynomial in R².",
    "compute": "Enumerate gᵢ=kᵢlᵢ≤56 and g₁−56≤H≤56−g₂. Put K=g₂−g₁+2H, L=K²−g₁²−g₂², α=k₁l₂, β=k₂l₁. In the V=1 case a rational P/C forces y²=α²R⁴+LR²+β². Enumerate signed factor pairs of (2α²R²+L−2αy)(2α²R²+L+2αy)=16H(H+g₂−g₁)(H−g₁)(H+g₂). If the product vanishes, the pairs share an endpoint: its linear equality gives P,C≤56(R+1) unless the pairs are identical. Since R≤x² and PC≥x⁸, this gives x≤7. For every retained case solve A(P/C)²−2KUV(P/C)+D=0 exactly; the reduced ratio fixes P and C. Check the prime factors and count squares in each seeded 57-term window. Report a counterexample only with 13 explicit square indices against the benchmark’s 12."
  }
}
