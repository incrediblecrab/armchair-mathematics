{
  "action": "deepen",
  "reason": "At n=324 the smallest tested margin occurred at k=45, the edge of the tested window. A complete row tests whether the margin keeps shrinking farther right and whether that produces a negative entry at a later depth.",
  "hypothesis": {
    "idea": "A failure may occur between the tested shoulder and the fixed-defect tail, at a depth beyond six. Test the complete n=324 row first.",
    "why": "Neither the window checks nor the fixed-defect certificates control this region. A whole-row search also has a rigorous stopping rule: once every interior entry satisfies a_k² ≥ 3a_{k−1}a_{k+1}, no later iterate can fail.",
    "compute": "Use the existing exact Toda extraction for every k through 324. Check that the row sums to 324! and reproduces the six reported margins at k=45. Apply L with exterior zeros until an entry is negative or the whole row meets the factor-3 bound. For a negative entry at (n,k,j), independently recompute the base counts on [k−j,k+j] by Gessel determinants and report the exact predecessor triple u,v,w and v²−uw. If n=324 is certified, reuse the lower-degree Toda coefficients to screen all smaller untested rows by the same stopping rule."
  }
}
