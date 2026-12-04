{
  "action": "deepen",
  "reason": "The reported evidence favors the fractional bound but does not prove it. Noncubic order 26 is the first unresolved class, and edge maximality gives a face constraint that makes its enumeration exhaustive.",
  "hypothesis": {
    "idea": "Every remaining order-26 candidate admits a core distribution that extends across a degree-two vertex.",
    "why": "On each face of a subdivided 3-connected cubic kernel, any two degree-two vertices must be within boundary distance two. Otherwise they could be joined inside the face without forming a triangle: all their neighbors lie on the boundary. Thus each face contains at most three degree-two vertices. For faces of length at most five this follows because at least three boundary vertices belong to the kernel; on longer cycles no four positions are pairwise within distance two. With d degree-two vertices there are 15−d/2 faces, so 2d ≤ 3(15−d/2). Hence d is even and at most 12.",
    "compute": "Enumerate cubic plane kernels on 26−d vertices for d=2,4,6,8,10,12. Label edges by 0, 1, or 2 subdivisions totaling d, pruning by the face-distance constraint and checking triangle-freeness. The reduced theta kernel cannot reach order 26. For each surviving graph delete one degree-two vertex x with neighbors u,v. On the core, require exact 3/8 marginals and maximize P(u,v both selected). Extension is possible exactly when this reaches 1/8, since x is available with probability 1/4+P(u,v both selected). Certify passes by rational distributions; for any failure output the graph and full-graph integer weights with exactly verified 8M<3W."
  }
}
