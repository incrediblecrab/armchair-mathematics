{
  "action": "deepen",
  "reason": "The proved one-edge cancellation suggests a specific graph for every packed shape at h=1. Unlike another width-four scan, this hypothesis predicts the entire Schur expansion before computing it.",
  "hypothesis": {
    "idea": "Read ρ′ top to bottom, left to right. Make each row a clique. Join each cell v to the rightmost leg(v) cells of the row immediately above, with no other edges. For this graph H, test Fρ=q^D X_H(q⁻¹), weighting proper colorings by descents in reading order.",
    "why": "Packedness makes the row lengths strictly increase in reading order, so the prescribed neighbors exist and H is a natural unit interval graph. A cell in column j has exactly j−1+leg(v) earlier neighbors, giving |E(H)|=D. For an upper cell with e=arm−leg, the rule retains its vertical edge when e=0 and deletes exactly e−1 formerly attacking edges into the lower cell of that column when e≥1. Thus it reproduces the proved single-defect graph and gives an unambiguous prediction when deletions overlap.",
    "compute": "Compare the graph tableau formula with the exact packed recurrence for every packed source through size 12, then for ρ=(3³,2⁴,1) at size 18. Compare individual Schur coefficients by degree, not just principal specializations. If they agree, seek a row-by-row weighted coloring identity proving the replacement. If they differ, isolate the first (ρ,λ,d) and compute the actual [q^d]fλ exactly: a graph mismatch alone is not a Wilson counterexample."
  }
}
