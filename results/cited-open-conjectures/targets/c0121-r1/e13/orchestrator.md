{
  "action": "deepen",
  "reason": "In the branched A6 seed, an F-step changes all five matching heights on the two central triangles by one, up to overall sign, and fixes the sixth. This tests both three-turn obstructions in the same row. The arbitrary-power result for this target covers E, not F.",
  "hypothesis": {
    "idea": "Test F-rows of M=(35)^r(17)^s(13)^a(57)^b(15)^c(07)^d in seed (02,24,46,06,04,68), with r,s,a,b positive. The first four arcs already use all three turns at both central triangles.",
    "why": "The two independently growing arcs 35 and 17 cross seed paths B–E–C and A–E–D–F. They share only E. After fixing a term of the remaining factors and the total heights, the only undetermined allocation is the split of the E-height. This makes unequal large powers accessible without expanding M.",
    "compute": "Tabulate the small factor (13)^a(57)^b(15)^c(07)^d. For each term and each feasible E-split, count p labeled copies of a path with prescribed heights by starting with C(p,h₁); for each nested adjacent pair multiply by C(hᵢ,hᵢ₊₁) for a subset or C(p−hᵢ,hᵢ₊₁−hᵢ) for a superset. Sum both path counts multiplicatively over every split and small-factor term before testing the row. Exhaust small powers first; then test unequal r,s up to 256 on interior rows where the dominant allocation changes between neighbors. Verify any failure by reporting the powers, five fixed Laurent exponents, and exact consecutive coefficients in F=68."
  }
}
