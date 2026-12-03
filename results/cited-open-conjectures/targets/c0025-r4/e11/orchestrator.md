{
  "action": "deepen",
  "reason": "The projective-plane examples attain 2/7, the closest known value above 89/325. A single torus calculation reduces the search across two infinite families to a specific list of exceptional stabilizers.",
  "hypothesis": {
    "idea": "Test every maximal stabilizer H in PSL₃(q) and PSU₃(q) for which the projective Singer torus order T divides |H|. All other stabilizers give δ≥2/7.",
    "why": "Set ε=1 for PSL₃ and ε=−1 for PSU₃, and T=(q²+εq+1)/gcd(3,q−ε). The cyclic torus of order T has normalizer order 3T, and each nonidentity element belongs to a unique conjugate of this torus. Every prime dividing T is at least 7. Thus if T does not divide |H|, at most gcd(T,|H|)≤T/7 elements per torus can meet a conjugate of H. The others contribute at least (T−T/7)/(3T)=2/7.",
    "compute": "Apply the divisibility test to the maximal-subgroup lists for both families, retaining explicit q conditions for every surviving row. For Singer normalizers, count regular elements of the mixed 2+1 torus whose orders do not divide 3T. For surviving small exceptional embeddings, sum the ambient class sizes missing H and report the exact margin 325D−89|G|. Treat T dividing |H| only as a screening result, not as evidence of a counterexample."
  }
}
