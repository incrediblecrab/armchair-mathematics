[
  {
    "idea": "At (k,ℓ,N)=(3,12,28), look for a triangle-free colouring whose exceptions to a five-cycle structure are essential. Here N is exactly the conjectured value.",
    "why": "The endpoint bound gives at most 225 blue edges, hence at least 153 red. Every red neighbourhood is a blue clique of size at most 11, so the total red-degree deficit from 11 is at most 28·11−2·153=2. The red graph is nonbipartite, since otherwise it has an independent set of size 14. A shortest odd cycle has at most two neighbours per vertex on it: three neighbours would split it into gaps of length at least two, with an odd gap giving a shorter odd cycle. Thus its length g satisfies 11g−2≤56, forcing g=5. On these five anchors there are at least 53 of the possible 56 red neighbour incidences, so at most three vertices miss the usual two-anchor pattern.",
    "compute": "Enumerate the exceptional anchor-neighbour masks with total missing incidences at most three. Every other vertex sees a nonconsecutive pair of anchors. Keep the vertex order free, forbid red edges between vertices sharing a red neighbour, and solve the remaining triangle and left-first AP₁₂ constraints. Do not prescribe edges between compatible types or fix a cyclic cut.",
    "progress_signal": "A 28-vertex mask with zero red triangles and zero blue AP₁₂ proves R>28. Checked UNSAT across all mask profiles rules out that direction at this pair, not just one five-cycle template."
  },
  {
    "idea": "At (6,7,33), search for a repair distributed around eleven consecutive triples, rather than enlarging an existing witness or changing only endpoint edges.",
    "why": "Start with blue edges within triples and between cyclically adjacent triples, red elsewhere. A red MC₆ would need six clockwise block gaps of at least two summing to eleven. Turning just the 11–1 interface red instead kills every blue AP₇: its outer edge now spans at most two triples. This creates exactly 3⁶ red cycles, all on blocks 1,3,5,7,9,11. Thus both failure modes are known exactly before searching.",
    "compute": "Keep each triple blue and cyclic block distances at least three red. Free every individual edge at block distances one and two: 22 interfaces of nine bits, with no equality constraints between interfaces. Use incremental SAT, adding a clause for each forbidden tuple found. Check the two baseline colourings first, then independently enumerate all 6- and 7-tuples of any candidate.",
    "progress_signal": "A 198-bit interface assignment with both counts zero proves R>33. A checked contradiction excludes the entire interface family; merely reducing the 729 baseline cycles does not count."
  },
  {
    "idea": "Test for a downward failure at (6,6): two nearly disjoint forced red pentagons may already force a target on 27 vertices, one below the conjectured 28.",
    "why": "By the certified R_ord(MC₅,AP₆)=23, every 23-subset of a blue-AP₆-free colouring contains a red MC₅. Mark one such pentagon P. Either its 22-vertex complement contains a second one, or adding any single vertex v of P to that complement forces a pentagon through v. Moreover, every vertex in a circular gap of a marked pentagon must send a blue edge to at least one of its two bracketing anchors; otherwise it inserts into a red MC₆.",
    "compute": "Run two proof-logging SAT cases with free interleavings. In the first, mark two disjoint red pentagons and impose both sets of gap constraints. In the second, forbid red pentagons on the 22 outside vertices and mark a pentagon through each v using four outside vertices; allow those five witnesses to overlap. Leave the outside colouring unrestricted rather than fixing the logged 22-mask.",
    "progress_signal": "Checked UNSAT proofs for both cases certify R≤27<28. A directly verified avoiding mask on 27 instead establishes the conjectured lower bound for this pair; a timeout establishes neither."
  }
]
