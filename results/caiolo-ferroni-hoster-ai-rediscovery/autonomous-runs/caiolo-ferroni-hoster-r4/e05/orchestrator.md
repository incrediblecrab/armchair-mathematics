{
  "action": "deepen",
  "reason": "Test pencils whose axes form overlapping graphic circuits. Unlike the shared-axis wings, completing two pencils on a triangle can force the third axis into their span. The pencil sizes can vary independently, and all sizes can be searched from one exact interpolation.",
  "hypothesis": {
    "idea": "Start with the six oriented incidence vectors v_e of K4 over Q. Give each edge a fresh independent direction z_e and include the points z_e+jv_e for 1≤j≤m_e, with m_e≥2. Retain any chosen subset of the original v_e. This gives rank nine; use the four-rim wheel for a rank-twelve variant.",
    "why": "A flat meets each pencil in zero points, one point, or the whole pencil. Along a flag, every singleton from a given pencil must be the same point. Thus each flag pattern has multiplicity equal to the product of m_e over pencils that appear as singletons, so the gamma polynomial is affine in each size separately.",
    "compute": "For a subset with selected original edges D and pencil counts k_e, its rank is |{e:k_e>0}| + rk_graphic(D∪{e:k_e≥2}). Use this to enumerate flat types and compute gamma exactly at m_e∈{2,3}; interpolate separately for each retained-axis set up to graph symmetry. Screen leading coefficients obtained by sending selected sizes to infinity, then search finite unequal integer sizes. For any apparent failure, report the graph, retained edges and sizes, rebuild H* by the interval Möbius recurrence, and certify that its square-free part has fewer nonpositive real zeros than its degree. A failed separator or a limiting polynomial alone does not count."
  }
}
