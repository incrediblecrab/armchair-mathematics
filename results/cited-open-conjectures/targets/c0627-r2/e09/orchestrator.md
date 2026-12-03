{
  "action": "deepen",
  "reason": "At q=9, k=r=5, the twelve-point B=0 case can be screened before enumerating twelve-point kernels. Delete a point with largest deficit d_i=8−m_i. Since the deficits sum to 11, no remaining deficit is at least 6 and at most two are at least 3. Thus the eleven-point core has tripling caps floor(m_i/3) equal to 2 except at at most two positions, where they are 1. The only new full-rank core screen beyond epoch 8 is the two-position case: at most 74,855·55=4,117,025 class–pair tests.",
  "hypothesis": {
    "idea": "Every twelve-point B=0 sequence has a 45-term zero sum. Extend only eleven-point cores that survive the tripling screen.",
    "why": "A capped ternary zero sum of length 15 triples to a 45-term zero sum modulo 9 for every lift. Jointly capped disjoint blocks of lengths (3,3) or (3,6) likewise suffice by the verified block reductions. Any such witness in a puncture survives restoration of the deleted point. When three positions have deficient tripling caps, deleting any one leaves the other two, so all three punctures must survive.",
    "compute": "Reuse the zero- and one-deficiency screens; test pairs of deficient positions for all three witness types, retaining lower affine ranks and repeated ternary columns. Extend surviving cores by the deleted column, deduplicate, and reject extensions with a witness in any puncture. For survivors restore exact caps, translate a multiplicity-eight point to zero, and test the other eleven points for a zero sum of length 37 through 45. Report a counterexample only with explicit mod-9 columns and multiplicities and an exact indexed length-45 coefficient of zero."
  }
}
