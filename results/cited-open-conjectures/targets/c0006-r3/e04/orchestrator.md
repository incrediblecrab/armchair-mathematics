{
  "action": "deepen",
  "reason": "At (4,8), the 24-vertex witness leaves one decisive test: an avoiding colouring on 25 vertices refutes the conjecture, while checked unrestricted UNSAT proves equality for this pair. The blue-edge bounds leave at most eight units of degree slack.",
  "hypothesis": {
    "idea": "Search at N=25 using the cyclic order of red neighbours to constrain the nearly saturated vertices, without fixing any witness edges.",
    "why": "Orient each red edge clockwise along an arc with no red two-edge detour. Each vertex has at most seven incoming and seven outgoing red neighbours. Since 125≤e_blue≤129, the sum of blue degrees above ten is at most eight. Thus at least 17 vertices have exactly seven red neighbours of each orientation. At each such vertex v, scan clockwise from v: every prefix must contain at least as many outgoing as incoming red neighbours. Indeed, the incoming neighbours in the prefix and outgoing neighbours in the suffix form one blue clique: a red cross-edge would give a detour on the outgoing arc. This clique has size at most seven.",
    "compute": "Encode ordered MC₄ and AP₈ avoidance with the orientation and conditional prefix constraints. Split by exact blue-edge total 125 through 129. For any SAT model, output its edge bits and independently count forbidden copies over all increasing 4- and 8-tuples. If all five cases are UNSAT, independently check each refutation before claiming R_ord(MC₄,AP₈)=25."
  }
}
