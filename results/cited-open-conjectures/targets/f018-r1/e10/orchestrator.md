{
  "action": "deepen",
  "reason": "Test two adjacent branching triangles in A₆. Cutting at their shared diagonal gives an exact way to search high powers: the two endpoints of a row can favor different allocations across the cut, even if each allocation separately gives a log-concave row.",
  "hypothesis": {
    "idea": "Use the seed (02,24,04,46,06,68), the compatible support (13,35,57,17,37,18), and the 24-direction. This support realizes all three turns at both 024 and 046. Four factors cross the separator 04: 35,17,37,18.",
    "why": "Up to overall sign, the height step B⁻¹e₂₄ is (−1,0,0,1,0,1). Thus all three coefficients have the same total height on 04, while heights change on both sides. In particular, 17 and 37 enter 04 from different sides of triangle 024 but both cross 68 afterward; 57 also crosses 68 without crossing 04. Fixing the 68 load therefore does not fix its allocation among those factors.",
    "compute": "For each crossing factor i of power mᵢ, let sᵢ count its labeled copies selected at height coordinate 04. Fix a particular subset of that size and tabulate the left and right order-ideal counts Lₛ and Rₛ independently. The exact coefficient at height h is Σₛ (∏ᵢ binom(mᵢ,sᵢ)) Lₛ(h₀₂,h₂₄) Rₛ(h₄₆,h₀₆,h₆₈), summed over Σsᵢ=h₀₄. Reuse these tables at h−v,h,h+v. Start with unequal powers of 17 and 37 and interior loads on 04 and 68; prioritize rows where the dominant allocations differ at the two endpoints. Compare the full integer sums, including zero midpoints. Independently verify any strict failure by Ptolemy expansion and report its Laurent center."
  }
}
