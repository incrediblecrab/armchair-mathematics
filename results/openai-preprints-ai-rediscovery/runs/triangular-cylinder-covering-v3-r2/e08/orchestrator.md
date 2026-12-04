{
  "action": "deepen",
  "direction": "P",
  "reason": "Complete the missing lattice-to-area transfer. The 13-direction counts give exactly the half bound after averaging, so this route can establish a sharp case for arbitrary Borel bases without assuming the bases are unions of grid cells.",
  "hypothesis": {
    "idea": "Use one uniform shift of the tetrahedral lattice for all 13 axes. For each primitive lattice direction, extend its generator to a unimodular basis and prove that the projected shift modulo the projected lattice is Haar-uniform. The shift need not be uniform on the planar projection of the original fundamental cube.",
    "why": "For a tetrahedron of volume V at mesh 1/22, the projected covolume along primitive generator u is 6V/(484‖u‖). Thus the expected number of shifted lattice lines selected by a base is its area divided by that covolume. Linearity of expectation needs no independence between axes.",
    "compute": "Recover and Lean-check the N=19,20,21 cuts. Their shift probabilities are 1/6, 2/3, 1/6, giving mean threshold 121 for e+0.7m+0.4f. Apply latticeShift_periodized_count and transfer planar volume to the stated Hausdorff area to obtain Σ cᵢ‖uᵢ‖area(Bᵢ) ≥ 3V/2, with c=(1,7/10,2/5). Whenever cᵢ‖uᵢ‖ ≤ diameter(T), projection along a longest edge gives minShadowArea(T) ≤ 3V/diameter(T), which suffices. Check the regular tetrahedron first; keep the axis restriction explicit."
  }
}
