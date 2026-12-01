{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Question 9.3. Do normal complexes with fd(∆) = 1 satisfy the Hirsch bound? By Main Theorem B and Proposition 8.3, the maximum of diam(∆) over normal 3-dimensional complexes with fd = 1 on n vertices lies between n − 7 (for n ≥ 14) and 2(n − 4).",
  "reason": "In Question 9.3, “3-dimensional” restricts only the follow-up estimate, not the question; Remark 5.5 identifies the target as “the Hirsch bound diam(∆) ≤ n − d”. The ten distinct triples cover seven vertices, so the complex is pure with d = 3, and 013 is not a face although 01, 03 and 13 are edges. The links at vertices 0 through 5 are paths and the link at 6 is the cycle 0–3–1–5–0, so all are flag and the deficiency is exactly one by §1(Ib): “fd(∆) = 0 if and only if ∆ is flag, and fd(∆) ≤ 1 if and only if ∆ is locally flag”. Facets through each vertex induce the connected line graph of its link, facets through each edge form a clique, and each facet lies only in itself. For the empty face, the full dual graph is connected: its successive distance layers from 012 are {012}, {123,025}, {136,056}, {036,156}, {034,145}, {345}, proving D ≥ 5 > 4 = n − d. Remark 4.3 distinguishes its seven-vertex example by “Of course ∆ is not normal”, and the family cited in Question 9.3 starts at eight vertices for d = 3 (Definition 8.1: “Fix d ≥ 3 and n ≥ d² − d + 2”).",
  "check_next": "Check the displayed layers by joining triples sharing two vertices. For the matching upper bound, verify that 012–123–136–036–034–345–145–156–056–025–012 is a spanning 10-cycle, which gives D ≤ 5."
}
