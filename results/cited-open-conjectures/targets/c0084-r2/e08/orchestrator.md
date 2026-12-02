{
  "action": "deepen",
  "reason": "The 96 jump-three pairs isolate a detector that cover searches miss. Removing only the relation ac=ca splits possible starts and endpoints while preserving both four-term braid relations. The length-11 seed already has two distinct lifts below the same top, so this deformation can be tested without first searching a large length ball.",
  "hypothesis": {
    "idea": "In the crystallographic Coxeter group with (m_ab,m_bc,m_ac)=(4,4,∞), a lift of a jump-three pair may retain a positive witness but lose its only eligible positive neighbor.",
    "why": "For w=babcbabcbab, both abacb and abcab are reduced subwords ending in b. They coincide in the old group but are distinct in the new one. For the lifted endpoint y=bacbabcb and start x=abacb, yx⁻¹=bacab is still a reflection: removing commutation alone does not kill that edge. The key tests are its degree and whether the other start has a replacement.",
    "compute": "Test both starts in the full ideal of the displayed w first. Then, in increasing top length, enumerate all length-preserving lifts of the 96 pairs by lifting reduced expressions and deduplicating group elements. For each comparable lifted pair compute K=D_R(x)∩D_R(w), degrees in the full ideal, and positivity anywhere in [x,w], not just at lifts of old witnesses. Certify a failure with an explicit positive witness and the complete list of actual upward reflection endpoints in M_K, each of degree ℓ(w)."
  }
}
