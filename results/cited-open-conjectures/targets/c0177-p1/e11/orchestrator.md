{
  "action": "deepen",
  "reason": "The five-port census found a join that is colourable only if D occurs on the cut. The next test is whether that requirement can propagate through a sequence of adjacent ports until neither cap can satisfy it. This reaches beyond order 13 without enumerating every larger five-port piece.",
  "hypothesis": {
    "idea": "Start with a five-port piece with ordered ports p₁,…,p₅. Choose i≠j, add new vertices x,y and edges pᵢx, xy, ypⱼ, and replace ports i,j by x,y. Iterate any word of these ten operations, then match the five ports to a second cap. Some nonempty word between hard caps may be uncolourable.",
    "why": "Each operation makes two new ports adjacent, so they cannot both take D, while leaving the other three ports untouched. Varying which pair is adjacent tests whether the available D placements shrink or recover. The zero-length words provide two distinct controls: the Petersen matching forbids every colouring; the reported 14-vertex trap forbids only colourings without D on the cut.",
    "compute": "Seed both halves of the explicit trap, the pentagon, and caps from the 3,420 residual layouts. Search operation words against all cap bijections. For each partial piece retain the jointly extendible colour assignments on the union of the radius-three port neighbourhoods, with their labelled induced graph; merge identical states. Check every closure with all four colours allowed, prioritising states with few compatible capped profiles. For any zero, output the seed edges, operation word and closing bijection, exclude Petersen, and independently certify UNSAT from distances in the reconstructed graph. If the state search is truncated, report the completed depth rather than inferring a fixed point."
  }
}
