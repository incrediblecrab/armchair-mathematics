[
  {
    "idea": "Build a 24-vertex graph around an induced C6 in which no three rim vertices dominate. Label the rim by Z/6. For each of its nine nonadjacent pairs S, add two vertices (S,0) and (S,1), each adjacent on the rim exactly to S.",
    "why": "Any three rim cops leave at least three rim vertices unoccupied. Two of those form a nonadjacent pair S, so (S,0) is a safe start. Edges among the 18 outside vertices can therefore be chosen to block induced paths without destroying this escape property. Mixed cop placements are the real test.",
    "compute": "Require outside edges to be invariant under rim rotation and simultaneous bit flip. There are exactly 16 free edge bits: two for edges within duplicate pairs, and equal-bit/different-bit choices for seven orbits of distinct profile pairs. Enumerate all 65,536 masks. Reject an induced P6 or a dominating triple. For survivors, compute the greatest set W of safe states (C,r) such that every simultaneous cop move C→C′ admits r′ in N[r] with (C′,r′) in W. Use cop multisets and allow passes.",
    "progress_signal": "The first useful survivor is P6-free with no dominating mixed triple. A counterexample certificate is its 16-bit mask, an exhaustive induced-path check with zero six-vertex extensions, and a closed W containing a start for every initial cop multiset."
  },
  {
    "idea": "Search all cut switches of the 26-vertex incidence graph of the projective plane over F3. A switch toggles adjacency across one vertex cut and leaves both sides internally unchanged.",
    "why": "This starts from the opposite direction: the seed already resists three cops. It is 4-regular of girth six, so a cop not on the robber's vertex can cover at most one of its four neighbors. Switching can introduce chords into long induced paths; whether enough escape moves survive must be tested anew.",
    "compute": "Use projective points [x] and lines [a], incident when a·x=0. Assign one Boolean cut bit per vertex and fix one bit to zero. For each of the 230,230 six-vertex subsets, test its 32 cut patterns modulo complementation. Whenever the switched subgraph is P6, forbid both complementary local assignments in SAT. Each model is exactly a P6-free switch. Filter for connectivity and domination, then run the exact three-cop fixed point on survivors.",
    "progress_signal": "A model with no dominating triple merits a game check; its cut bits and a trap covering every initial placement would certify a counterexample. An UNSAT proof would instead exclude every switch of this seed on induced-path grounds alone."
  },
  {
    "idea": "Target k=7 directly: look for a P7-free Cayley graph on A5 where four cops cannot cover all moves from even one robber vertex unless a cop already occupies it.",
    "why": "Left translation turns a local escape test at the identity into a strategy everywhere. From a safe state no cop can land on the robber this turn. If the four new cop positions cannot cover the robber's closed neighborhood, the robber can restore safety indefinitely.",
    "compute": "Join x to y when x⁻¹y belongs to S. Enumerate inverse-closed S excluding the identity and invariant under conjugation by (123): there are 13 connection-set orbits, hence 8,192 masks. Keep connected graphs and test for induced P7 by extending paths from the identity e. On P7-free survivors, use 60-bit neighborhood masks to test whether N[e] is contained in the union of N[c] over any four distinct c other than e. Distinct quadruples suffice because repeated placements can be extended to four distinct vertices.",
    "progress_signal": "A mask with zero induced P7 extensions and zero covering quadruples certifies c≥5: the same local test gives a safe initial vertex by applying it at any unoccupied vertex. Finding a covering quadruple rejects only this particular escape strategy, not the graph itself."
  }
]
