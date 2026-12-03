{
  "action": "team",
  "reason": "The near misses all have a positive neighbor that survives the maximality filter. Test whether that rescue persists for unrestricted tops and several simultaneous right descents, rather than extending another prescribed family.",
  "hypothesis": {
    "idea": "Search three crystallographic systems in parallel: all of finite F₄, affine C̃₃ by increasing top length, and the hyperbolic rank-three system with (m₁₂,m₂₃,m₁₃)=(6,4,2) by increasing top length.",
    "why": "F₄ permits a complete exceptional-type test. C̃₃ allows two disjoint descent constraints or a rank-three parabolic. The hyperbolic system tests a different regime with both double and triple bonds and a finite dihedral parabolic of order 12.",
    "compute": "For each top w, build [e,w] exactly. For every y in it, delete each letter in turn from one reduced word for y: the resulting elements are precisely its lower reflection neighbors, including noncovers. Reverse these lists to get upward neighbors and compute all defects before filtering. Propagate positive witnesses downward along covers. At each zero-defect x with a witness, take J=D_R(x)∩D_R(w) and test every upward neighbor u for J⊆D_R(u) and q_w(u)>0. If none qualifies, return reduced words for x,w,z, the set J, ℓ(w), and the complete eligible-neighbor list with exact degrees. Otherwise report the fully exhausted top lengths separately."
  }
}
