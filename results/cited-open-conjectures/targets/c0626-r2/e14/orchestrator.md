{
  "action": "extremes",
  "reason": "Test whether one finite computation excludes the entire large-exponent tail, even when copies at the same cube vertex have different tags. This is stronger than testing the constant-tag cube at q=128. No counterexample is currently certified.",
  "hypothesis": {
    "idea": "For G=C_q³⊕C₂² with dyadic q, the Boolean cube has a uniform cutoff: at some fixed dyadic depth d, every admissible capacity profile already forces a 3q-sum for every q≥16d.",
    "why": "Any m+2 tags in C₂² contain a zero-sum of length m for even m≥4: use equal pairs if at most two multiplicities are odd; if all four are odd, take one of each tag and finish with pairs. Thus a 6q−1-term avoider has c_v≤q+1 at each vertex, since a q-sum forces a 3q-sum by the reserve argument. Put h=q/d≥16 and p_v=⌊max(0,c_v−2)/h⌋. Then 0≤p_v<d and 6d−8≤Σp_v≤6d−1: the lower bound follows from c_v≤hp_v+h+1. Any projected 3d-sum x≤p lifts by selecting hx_v terms with tag sum zero separately at each used vertex.",
    "compute": "Starting at d=2, enumerate prefixes in that fixed sum window. Discard p if there is an integer 0≤x≤p with Σx_v=3d and Σx_v v=0 mod d. Extend only survivors to 2p+ε for ε∈{0,1}⁸, doubling d each round; the floor definition makes these extensions exhaustive. Record survivor counts by depth. An empty frontier at d excludes all split-tag cubes for dyadic q≥16d. A surviving prefix is not a counterexample: report one only after specifying all tagged multiplicities at an actual q and computing N₃q=0 exactly."
  }
}
