{
  "action": "deepen",
  "reason": "Test a different obstruction from the rank-five flag inequality: two real-rooted endpoint polynomials can have a non-real-rooted mixture. A cycle of edge bundles gives an explicit matroid for every integer mixing parameter, so a failed mixture need not remain a relaxed example.",
  "hypothesis": {
    "idea": "Take the bicircular matroid of an r-cycle whose edge i has p_i parallel copies. A transversal choosing one copy per bundle is a free basis: deleting any chosen edge leaves a spanning tree, and adding any edge to that tree gives a basis. Tighten selected transversals into circuit-hyperplanes, requiring that no two agree in r−1 coordinates.",
    "why": "Every k from 0 to K=(∏p_i)/max p_i is attainable. Label copies from 0 in each bundle and take the first k transversals whose label sum is 0 modulo max p_i. Each tightening replaces its r Boolean hyperplanes by one circuit-hyperplane. No removed hyperplane is shared, so the change in the rank-flag counts, and hence in H*, is exactly additive.",
    "compute": "Compute the untightened H₀ from DH*=U, grouping flats by bundle occupancies 0, 1, or p_i; bicircular rank is r minus the number of tree components, counting isolated vertices. Then H_k=H₀+kΔ_r, where Δ_r=H*(U_{r−1,r}⊕U_{1,1})−H*(U_{r,r+1}) is the universal one-tightening correction. Start at ranks 7–12 with p_i in {2,q}, testing clustered and alternating large bundles. Check endpoint gamma polynomials for a common interlacer; where that fails, isolate discriminant crossings in k and Sturm-count attainable integers on and between them. For any failure, report the bundle sizes, k, and an independent exact kernel calculation."
  }
}
