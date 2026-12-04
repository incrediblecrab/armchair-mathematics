{
  "action": "deepen",
  "reason": "The six-dimensional near misses have a second obstruction: the face maximizing s=u₄+u₅ has s=1 and dimension at least two, but a g-fixed lattice point has u₄=u₅ and hence even s. A single two-point cap orbit can remove both this face and the known odd-r rectangle without changing the lattice.",
  "hypothesis": {
    "idea": "For the near miss with sign ε=±1, put a=v₃, b=v₂₂, c=v₂₅ and adjoin the V-orbit of y=b+c+(ε−1)a. Test whether this cap, or a nearby cap with the same geometry, preserves the negative multiplicity.",
    "why": "The midpoint of the segment from a to y is (b+c+εa)/2, the center of the offending rectangle conv(b,c,b+εa,c+εa). Thus the rectangle cannot remain a face. The new r=2 maximum is the h-fixed vertex y, and the new s=2 maximum is the segment [y,gy]. Its midpoint is the V-fixed lattice point v₁₅+v₄₈ for ε=1 and v₄₈ for ε=−1. This repairs two exposed-face obstructions at once; it does not assume the other faces pass.",
    "compute": "Test these two hulls first. Then enumerate all h-fixed caps y′ in L at (s,r)=(2,2) for which (q+y′)/2 lies in the relative interior of the rectangle for some h-fixed q in the original s=0 layer; this is a bounded lattice search. For each cap orbit also test full-dimensional single-orbit deletions among the old vertices. Screen every face orbit of dimension greater than one, including P, for a whole-stabilizer witness. For survivors compute the four fixed-dilate counts through m=3 and test (φ₃(1)+φ₃(h)−φ₃(g)−φ₃(hg))/4 exactly; check the remaining characters and degrees before discarding a face-valid hull."
  }
}
