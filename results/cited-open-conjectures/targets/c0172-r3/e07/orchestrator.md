{
  "action": "deepen",
  "reason": "The face-insertion certificates can cover fillings of unbounded depth if a triangular disk can replace a degree-three vertex without losing its contribution at the three corners. This gives a concrete closure test rather than another order cutoff.",
  "hypothesis": {
    "idea": "Every nontrivial triangular filling generated from small cores admits an internally valid coloring with boundary colors 0,1,2 in which each boundary corner already sees at least three colors within the disk.",
    "why": "A face-insertion witness makes each selected face rainbow. If a filling has the proposed property, permute its colors to match that face. Its corners are then satisfied regardless of neighboring fillings, and untouched base vertices keep their neighborhoods. The fillings need not supply the same fourth color.",
    "compute": "Enumerate triangular disks with no separating triangle through order 15, with each inequivalent outer face marked. For each subset of bounded faces, insert one degree-three vertex per selected face and test the proposed property exactly, fixing only the ordered outer colors to 0,1,2. If every mask passes, induction certifies arbitrary recursive substitutions of these cores into the previously certified root masks. If a mask fails, retain the explicit disk and compute its unrestricted joint table of boundary colors and corner neighborhood masks over internally valid assignments. Test those tables in root disks; report a counterexample only if an explicit assembled disk has certified unrestricted D*>0."
  }
}
