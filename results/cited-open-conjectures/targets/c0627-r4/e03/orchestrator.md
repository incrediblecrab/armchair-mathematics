{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the (q,r,k)=(9,4,4) search restricted the two extra support points to a four-symbol alphabet. Removing that restriction can settle the entire seven-point, full-affine-span family at T=68.",
  "hypothesis": {
    "idea": "Test whether some sequence on 0,e₁,…,e₄,u,v with unrestricted u,v in C₉⁴ avoids a 36-term zero sum. Every seven-point support of full affine span has this form after an affine change of coordinates.",
    "why": "Write each multiplicity as 9hᵢ+bᵢ, with 0≤bᵢ≤8, and H=Σhᵢ. Length 68 forces H≥2; H≥4 immediately supplies 36 terms. If H=3, the residual sequence has length 41=D(C₉⁵). Appending a coordinate 1 to each term yields a nonempty zero sum of length 9, 18, 27, or 36, which the reserved blocks extend to 36. Thus only H=2 and Σ(8−bᵢ)=6 need searching.",
    "compute": "Budget 40 runs for an exact finite-domain search. For each of the 81 residue counts a,b at u,v, set cⱼ=(−auⱼ−bvⱼ) mod 9 at eⱼ and c₀=(−a−b−Σcⱼ) mod 9, using least residues. Let c include all seven counts and J=Σcᵢ/9. This choice reaches 36 exactly when every cᵢ≤9hᵢ+bᵢ and J≤4≤J+2−#{i:cᵢ>bᵢ}. Require all 81 choices to fail simultaneously. Verify any model by independent indexed subset DP at length 36; if the search times out, report only the parameter classes actually exhausted."
  }
}
