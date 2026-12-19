{
  "action": "deepen",
  "reason": "The missing step is necessity: does every target circuit give a weight solution? A midpoint determinant identity appears to prove this for odd half-lengths at k=2n−4. If so, an exhaustive zero weight count would certify a counterexample without assuming edge-transitivity.",
  "hypothesis": {
    "idea": "For odd n, a length-2n circuit exists at k=2n−4 if and only if some nonzero weights on C_n satisfy Q_c(z)=z^n.",
    "why": "Encode an edge by a matrix M(x) modulo x^n with constant term I. Its degree-one off-diagonal entries are (l_0,r_0); for j≥1 its degree-2j diagonal entries are (r_{4j−2},l_{4j−3}) and its degree-(2j+1) off-diagonal entries are (l_{4j},r_{4j−1}). Equation (1) recovers the edge and makes left and right increments act by right multiplication by upper and lower shears with entries ux and vx. Since M is invertible, closure is independent of the starting edge. Let A be the first n shears and B the inverse of the remaining product. Closure gives A=B modulo x^n. For odd n their only degree-n terms lie in opposite off-diagonal entries. Comparing det A=det B=1 then forces A12−λA21=s x^n for nonzero λ,s.",
    "compute": "Verify the encoding and expand that identity by the path matching recurrence. For first-half increments w_i, take c_i=1/(w_i w_{i+1}) for i<n and c_n=−λ/(w_n w_1); the identity should give exactly Q_c=z^n. Calibrate against the known q=4 joins at n=11,13, then exhaust q=4,n=17 up to rotation and common scaling. Retain an explicit increment word if positive, or a reproducible exact count and the necessity proof if zero."
  }
}
