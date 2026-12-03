{
  "action": "deepen",
  "reason": "Weight each root by the reciprocal of its closed nonneighborhood size. This gives every part of a complete four-partite graph total weight one, so the resulting PSD witness meets the target exactly on every such graph, including the unbalanced example that defeated the edge witness.",
  "hypothesis": {
    "idea": "For r=4, set B=J−A, d_v=(B1)_v, S=Σ_v 1/d_v, g=1−1/r, H_vx=(B_vx−1/r)/√d_v, and Y=HᵀH. Test whether E=A+Y−gJ satisfies ‖E‖_F²≤2gn²(r−S)/r² on the remaining density-eligible graphs.",
    "why": "Caro–Wei on the complement gives S≤r. Direct summation gives ⟨J,E⟩=n²(S−r)/r², so the proposed bound is exactly equivalent to ‖A+Y‖_F²≤n²g². On every complete r-partite graph, Y=B−J/r and E=0. This test is independent of the pending r=3 audit.",
    "compute": "Evaluate the slack in exact rational arithmetic on weighted templates, prioritizing those surviving the block and core screens. If the fixed witness fails, test Y=tHᵀH with t≥0 and replace 1/r in row v by (1−θ)/r+θd_v/n, 0≤θ≤1. For any persistent failure, certify the actual clique number and isolate the positive adjacency roots: only a squared-root sum above n²g² refutes (3), not a failed PSD witness."
  }
}
