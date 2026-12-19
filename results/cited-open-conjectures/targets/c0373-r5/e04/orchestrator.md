{
  "action": "deepen",
  "reason": "At n=341 the ratio below 3 still exceeds the persistence threshold. A more promising test is the gap between the soft edge and the linear right tail: sparse samples can miss a site whose margin is small relative to both neighbors.",
  "hypothesis": {
    "idea": "A first failure may occur in the crossover from k near 2√n to k near n^(3/4), where the weakest site need not be the one with the smallest initial ratio.",
    "why": "On a positive row, set m_k=1−1/R_k. When the margins are positive, the next ratio is exactly R'_k=R_k²m_k²/(m_{k−1}m_{k+1}). Thus a local dip in m_k can drive R'_k below 1. Testing consecutive sites measures this mechanism directly.",
    "compute": "First complete rows 325–341 and reproduce the recorded n=341, k=202 depth-6 ratio as a cross-check. Then test every k from ceil(2√n) to floor(n^(3/4)) for n=729,1024,2048,4096, with a halo of one base site per planned iteration on each side. Use exact Toda base counts and exact or outward-rounded ratio iteration through ceil(log₂ n)+2, retaining neighbors even after a site reaches the sufficient bound 8/3. Report any sites still unprotected. For a suspected negative, independently rebuild its base stencil and give (n,k,j) and the exact preceding triple u,v,w with v²−uw<0."
  }
}
