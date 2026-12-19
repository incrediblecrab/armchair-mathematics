{
  "action": "deepen",
  "reason": "The nonspecial affine C₂ search missed most displacements. Folding into affine A₃ offers a way to test all displacements and all lengths: along each reflection family, the offsets contributing to the degree form one integer interval.",
  "hypothesis": {
    "idea": "Decide corrected lookup in affine C₂ by an exact Presburger search, starting with x,w maximal for J={a,c}.",
    "why": "Use the Bruhat-order-preserving folding with generators s₀, s₁s₃, s₂. For a period-four affine permutation f, its rank at (i,4n+s) is Σᵣ max(0,hᵣ−n), where hᵣ=⌊(i−r)/4⌋+⌊(f(r)−s)/4⌋+1 and i,s,r range from 1 to 4. Thus f≤w iff, for each i,s and m=1,…,4, the sum of the m largest hᵣ for f is at most the corresponding sum for w. For f=t_{α,k}y the residues are fixed and each hᵣ is affine in k. Bounding every m-entry subset sum gives linear inequalities in k, whose intersection is an interval.",
    "compute": "Derive the integer endpoints for each of the four positive C₂ root directions and sum the interval sizes to obtain d_w(y); use d_w(w)=ℓ(w). Cross-check against subword enumeration, then solve for x≤z≤w with d_w(x)=d_w(w)<d_w(z), excluding every upward reflection neighbor of x whose degree differs from d_w(w). Split by finite Weyl parts, not by translation bounds. For a satisfying assignment, independently certify reduced words and every neighbor degree; if all nonspecial strata are unsatisfiable, retain the exact certificate and remove the maximality constraints."
  }
}
