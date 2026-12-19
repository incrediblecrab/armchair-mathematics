{
  "action": "team",
  "reason": "A strict gap needs two independent certificates: a feasible design and an upper bound on the entire dictionary LP. Small polygons make both tractable.",
  "hypothesis": {
    "idea": "Test three routes in parallel: rational right triangles with an oblique side; reflection-symmetric trapezoids with movable mirror-pair sites; and polygons built around a known reversible design by extending a hull edge so a design site is no longer a vertex.",
    "why": "The dictionary's leaf equation need not hold at a site with two or more incident conductances. Such a site in the interior of a side is a concrete omission to test, though omission alone does not prove a gap.",
    "compute": "Screen by comparing S with S augmented by rational side and interior sites. For a strict numerical gap, recover exact masses and conductances and verify (2.1). Enumerate every dictionary root exactly. Certify the upper bound by finding θ in [0,1], c < min(A,B) of the witness, and vectors y_i on S such that c ≥ θu_i²+(1−θ)v_i²+y_i·Λx_i for every site and (y_i−y_j)·(x_i−x_j) ≥ 0 for every pair. Summing against masses and using (2.1) then proves L_S ≤ c."
  }
}
