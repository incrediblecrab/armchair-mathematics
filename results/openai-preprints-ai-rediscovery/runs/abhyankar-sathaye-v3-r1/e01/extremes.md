{
  "reduction": "The smallest unresolved dimension is n=3. For n=1 the quotient condition makes (F) maximal, so F is linear; n=2 is the Abhyankar–Moh–Suzuki theorem. The general statement is the Abhyankar–Sathaye embedding conjecture. I obtained no Lean proof of either answer. In dimension three, fix the quotient map q:A=ℂ[x,y,z]→ℂ[s,t] with kernel (F), choose lifts U,V of s,t, and put H=(U,V,F). Substitution by H identifies ℂ[s,t,T]/(T^k) with A/(F^k): it is an isomorphism modulo T, and multiplication by successive powers of F identifies the corresponding successive layers. Let Q_k be the inverse images of x,y,z, represented with T-degree less than k, and h_k(H) their maximum T-degree.",
  "extreme_profiles": "There is an exact gap test. If deg H≤d, k≥2 and d·h_k(H)<k, then H(Q_k)=(s,t,T) holds identically: it holds modulo T^k and both sides have T-degree less than k. Thus the three components of Q_k generate ℂ[s,t,T]; they are algebraically independent by transcendence degree, so Q_k is a polynomial inverse. Set k=d³+1 and minimize h_k(H) over all lifts with deg H≤d, calling the result M_F(d) when such lifts exist. If F is a coordinate, M_F(d) stays bounded as d grows: one fixed completion suffices, since its other two coordinates can be changed to match q. If F is not a coordinate, M_F(d)≥d²+1 at every admissible d. A counterexample therefore needs persistent growth for one F across all choices of lifts, not merely unbounded completion degrees along a family of different F. The same test applies in dimension n with k=d^n+1 and threshold d^(n−1).",
  "families": [
    {
      "idea": "Compute the minimum over a whole degree bound, rather than testing selected lifts.",
      "why": "At k=d³+1, M_F(d)≤d² is equivalent to existence of a completion of degree at most d: the gap test gives sufficiency, and the standard inverse-degree bound in three variables gives necessity.",
      "compute": "Starting with fixed lifts U₀,V₀ and d at least their degrees and deg F, parameterize U=U₀+FL, V=V₀+FN with deg L,deg N≤d−deg F. For each r=x,y,z, repeatedly record a=q(r) and replace r by (r−a(U,V))/F. The first k recorded polynomials are precisely the T-coefficients of Q_k. Vanishing of those above a proposed threshold is a finite polynomial system in the lift parameters.",
      "progress_signal": "A solution at threshold d² certifies a completion. For a disproof, one needs an obstruction to these systems valid for every sufficiently large d for the same quotient map."
    },
    {
      "idea": "Calibrate near-failure with W=z+x^m, V=y+W^m, F_m=x+V^m for m≥2.",
      "why": "All three variables occur, and the least possible inverse T-degree grows exactly as m despite every F_m being a coordinate.",
      "compute": "The completion (W,V,F_m) has inverse x=T−V^m, y=V−W^m, z=W−(T−V^m)^m. Conversely, an inverse of T-degree less than m would, by fixing its other two inputs, give a polynomial section F_m=T with x,y,z all of degree less than m. Then x=T−V^m forces V constant and deg x=1. Hence deg W=m and deg y=m², a contradiction.",
      "progress_signal": "The optimal terminating depth is unbounded across this family. No fixed truncation depth can be required to exhibit a polynomial inverse for every coordinate."
    },
    {
      "idea": "Rule out the entire regime F=x^m y+p(x,z), even as m grows.",
      "why": "If B=A/(F) is a polynomial plane, then B/(x−1)≅ℂ[z]. Abhyankar–Moh–Suzuki makes x−1, hence x, a coordinate of B. Consequently B/(x)=ℂ[y,z]/(p(0,z)) is a polynomial line, forcing p(0,z) to be linear with nonzero slope.",
      "compute": "Lift the affine inverse of p(0,z) one power of x at a time to a compositional inverse b(x,T) of p(x,z) modulo x^m; at each step the correction divides only by the nonzero slope. Then G=(z−b(x,F))/x^m is polynomial. The inverse formulas z=b(x,T)+x^m G and y=(T−p(x,b(x,T)+x^m G))/x^m are polynomial by the same congruence.",
      "progress_signal": "This gives an actual completion (x,G,F) for every m under the quotient hypothesis, so arbitrarily high multiplicity of x alone cannot produce a counterexample."
    }
  ]
}
