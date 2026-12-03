{
  "action": "deepen",
  "reason": "At (a,b,N)=(7,4,21), every avoiding coloring must have at least nine blue degree-12 vertices. One such vertex gives a small, exhaustive search that does not assume consecutive red cliques.",
  "hypothesis": {
    "idea": "Anchor the search at a blue degree-12 vertex v. Its neighbors split into two red 6-cliques, with a blue perfect matching between them.",
    "why": "Read the blue neighbors in cyclic order starting just after v. A forward blue path on three neighbors would close through v to a monotone C4. Thus every blue edge among the neighbors goes from a source to a sink. Each side is a red clique of size at most six, so every blue degree is at most 12. The peeling bound gives at least binom(16,2)=120 blue edges, hence total deficit from degree 12 at most 12 and at least nine degree-12 vertices. At degree 12 the neighborhood has independence number at most six, so König's theorem gives a perfect matching. Every matched source precedes its sink.",
    "compute": "Enumerate the 132 Dyck words for the six sources and six sinks, and all 13 cuts restoring the linear order on v and its neighbors. Discard a skeleton if its forced red edges already contain either P7 orientation. For each survivor, use SAT to interleave the eight nonneighbors of v, keeping all eligible source–sink edges optional and enforcing the degree-deficit bound. Test both red orientations and blue monotone C4 exactly; report a coloring with counts (0,0,0) or an exhaustive exclusion."
  }
}
