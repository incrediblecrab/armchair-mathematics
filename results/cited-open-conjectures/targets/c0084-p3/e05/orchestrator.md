{
  "action": "team",
  "reason": "The D5 and affine D4 examples each have only one surviving detector, so removing that detector is a concrete target. Adjacent omissions in E6–E8 give an independent exact search that does not repeat the commuting case.",
  "hypothesis": {
    "idea": "Test three ways a detector could disappear: lengthen the long arm of the D5 example; replace commuting omissions by ordered adjacent omissions in exceptional type; break triality near the affine D4 example.",
    "why": "The D5 start is exactly the longest element of the parabolic omitting the branch node, so it has a canonical analogue in every D_n. For adjacent i,j, the reduced expression s_i s_j is unique: a reduced word avoids it precisely when it splits into a prefix without i and a suffix without j. This makes the exceptional search inexpensive without restricting witnesses.",
    "compute": "1. In D6–D8 omit the branch node, set x=w_J, and scan every maximal top w for q_w(x)=0. Test all eligible reflection neighbors first; if all have zero defect, scan the quotient interval for a positive witness. 2. In E6–E8 test every ordered adjacent pair with w=w0 s_i s_j and K=S minus {j}. Writing P_k for the parabolic omitting k, the complement of I_w is w0 P_i P_j, so q_w(v)=2 minus the number of reflections sending v into that set. Test every zero start in M_K, checking maximality on the actual reflected element, not its projection. 3. In affine D4 retain J={1,3,4} and test maximal tops obtained by up to two reduced-word insertions above the length-12 example, including non-triality-fixed starts. For any failure, return explicit x,z,w,J and the full-interval degrees at x, z, and every eligible upward reflection neighbor, including noncovers."
  }
}
