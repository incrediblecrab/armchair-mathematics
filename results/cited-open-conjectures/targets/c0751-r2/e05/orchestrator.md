{
  "action": "deepen",
  "reason": "The previous grid tests fixed two projections or prescribed which chords stay parallel. Fixing only the planar sites allows an exact search over all real heights, including lifts that split parallel classes. No height cutoff is needed.",
  "hypothesis": {
    "idea": "An untested all-even planar grid mask may have a noncoplanar all-even singleton lift. Enumerate masks up to grid symmetry in 4×4, then 4×5 and 5×5 grids, retaining those with even cardinality and even projection counts at every planar secant normal.",
    "why": "For fixed base coordinates, both spatial parallelism and det(d,e,p_i−p_j)=0 are linear conditions on the heights: only the height row of the determinant varies. Thus Boolean combinations of rational linear equalities can express the exact direction test, including exceptional heights and collinear triples.",
    "compute": "Pin three noncollinear sites to height zero by subtracting an affine function, and require some other height to be nonzero. Use a rational linear-arithmetic solver. At each model run the exact direction test. For a failing secant d, impose even parity on the indicators that p_i has no earlier p_j with p_i−p_j parallel to d. For a failing cross product d×e, impose even parity on the analogous first-occurrence indicators using det(d,e,p_i−p_j)=0, guarded by d×e≠0. Keep d,e tied to endpoint labels, not their current numerical values, so each cut remains valid as heights change. There are finitely many labels. Return rational coordinates and the complete direction-count certificate for a survivor, or report only the mask families exhausted."
  }
}
