{
  "action": "deepen",
  "reason": "At (5,7), the best 27-vertex colouring misses by four blue paths, but the repair searches fixed much of its structure. Every possible counterexample has a degree-18 red vertex, giving a small exact search that need not fix any seed edges.",
  "hypothesis": {
    "idea": "Search for a 27-vertex avoider by classifying the ordered red neighbourhood of a degree-18 vertex v.",
    "why": "Scan the 18 red neighbours cyclically starting just after v. A red increasing path on four of them closes through v to form MC₅. Thus longest-path ranks are 1, 2, 3. Each rank is a blue clique of size at most six, so each has exactly six vertices. Every pair whose ranks are nonincreasing in scan order is forced blue.",
    "compute": "For each pair of ranks, enumerate the 924 words with six of each rank in physical order and all 13 cuts for v. Discard a word/cut if its forced blue edges contain a standard AP₇ in physical order, not rotated order. Impose these pair tables on the 18 neighbours of one anchor in SAT; leave the eight nonneighbours anywhere. Branch on e_red=231+q for 0≤q≤12 and require at least 3+2q degree-18 vertices, since the total degree deficit is 24−2q. Use the four-path seed only as a branching preference. For any model, output the edge mask and independently count red MC₅ and blue AP₇ over all 80,730 five-subsets and 888,030 seven-subsets; zero in both certifies R_ord≥28 rather than 27."
  }
}
