[
  {
    "idea": "Glue two planar patches along an induced path a-b-c. Look for patches that force incompatible values of t = P(a and c are both selected).",
    "why": "By thinning sampled independent sets, all marginals can be made exactly 3/8. On this path the probabilities of the states empty, a, b, c, ac are then t−1/8, 3/8−t, 3/8, 3/8−t, t. Thus two patch distributions can be glued exactly when their attainable t intervals intersect. This tests a correlation that matching individual port marginals misses.",
    "compute": "Take triangle-free cubic polyhedral graphs on 8–16 vertices. At each facial path a-b-c, delete one off-path edge at each endpoint and optionally the third edge at b. For each resulting patch, minimize and maximize t by rational LP over independent sets with all marginals 3/8. Compare cached intervals, pairing patches only if at least one has degree two at b; gluing along the facial path then preserves planarity and maximum degree three.",
    "progress_signal": "Disjoint rational intervals certify failure on the explicitly labeled union. Intersecting intervals rule out that pair: sample the common path state first, then sample each patch conditionally. Record the closest interval endpoints even if every pair is compatible."
  },
  {
    "idea": "Search small fullerenes for a cluster of pentagonal faces on which every independent set loses too many vertices.",
    "why": "An independent set takes at most two vertices from a pentagon, but 3/8 marginals require an expected 15/8. The allowed expected deficit is only 1/8 per pentagon. Several adjacent pentagons could exceed that allowance even when the graph's unweighted independence number meets the bound.",
    "compute": "Generate the fullerenes on 20–36 vertices. For their twelve pentagons F, choose rational coefficients a_F ≥ 0 summing to one to maximize D = min_I Σ_F a_F(2−|I∩F|). Solve by rational LP, finding each minimizing independent set by exact maximum-weight independent set with w(v) = Σ_{F containing v} a_F. Skip the LP if one independent set takes two vertices from every pentagon: it certifies D = 0 for every choice of coefficients.",
    "progress_signal": "D > 1/8 is decisive: w(V) = 5 and α_w = 2−D, so clearing denominators gives 8α_w < 3w(V). Save the face cycles and integer weights. An optimum in (0, 1/8] identifies a genuine conflict between pentagons, but not a counterexample."
  },
  {
    "idea": "Look for a planar subcubic remnant of the 13-vertex graph with vertices modulo 13 and edges of differences ±1 and ±5.",
    "why": "The parent is triangle-free and has independence number four, so it starts strictly beyond the fractional threshold at 13/4. Deleting edges to meet the degree and planarity requirements can destroy the uniform-weight obstruction without necessarily destroying every nonuniform one.",
    "compute": "By translation, center a two-edge path at 0. Delete its two edges and a perfect matching of the remaining ten vertices using parent edges. This leaves degree two at 0 and three elsewhere. Try deleting zero, one, or two further edges; retain the inclusion-maximal planar results up to isomorphism. For each, enumerate the 8192 vertex masks and solve the rational LP minimizing M subject to w ≥ 0, Σ_v w(v) = 1, and w(I) ≤ M for every independent mask.",
    "progress_signal": "M < 3/8 yields an edge list and, after scaling, integer weights whose maximum can be rechecked against all masks. If every M ≥ 3/8, this deletion family is ruled out; like the logged families, that supports the fractional extension without settling it or the historical attribution."
  }
]
