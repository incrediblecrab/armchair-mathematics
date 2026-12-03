{
  "action": "deepen",
  "reason": "The q=32 tagged cube is untested, and an exact reduction makes it unnecessary to enumerate all 32 multiplicities independently. Unlike the proposed quadrupling screen, the reduction preserves the existence of a counterexample.",
  "hypothesis": {
    "idea": "Test G=C₃₂³⊕C₂² on the tagged Boolean cube. Here D(G)=1+3·31+2=96 and K=3, so the target is 191 terms with no 96-term zero sum. It suffices to allow at most one repeated tag at each cube vertex.",
    "why": "At a vertex let a be its four tag multiplicities and A their total. A selection with count-parity mask m∈{0,1}⁴ exists at exactly the lengths j≡|m| mod 2 between |m| and A−dist(m,a mod 2), provided m uses only present tags; dist is Hamming distance. Its tag sum depends only on m. Pool all same-tag pairs at one originally present tag, leaving each odd singleton in place. This preserves A and a mod 2 and can only shrink the support, so it introduces no new local (length, tag sum). Thus any avoiding profile compresses to an avoiding profile.",
    "compute": "Search the compressed profiles up to cube symmetry. Apply the 32-sum screen locally: a 32-term projected zero sum must lie at one vertex, since each Boolean coordinate must be constant. For the 96-term test, choose a local mask and admissible length j_v at each vertex; require Σj_v=96, each Σv_i j_v∈{0,32,64,96}, and total tag XOR zero. Each hit supplies a cut excluding every profile containing its selected multiplicities. For any avoiding survivor, output its multiplicities and independently recompute the exact indexed coefficient [z^96 X^0]∏(1+zX^g)^{a_g}. Report a family exclusion only if the compressed search is exhaustive."
  }
}
