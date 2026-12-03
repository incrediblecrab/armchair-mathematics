{
  "action": "deepen",
  "reason": "The one- and two-part shapes are the only untested shapes in the G(3,5) residue block at total degrees 15 and 18. One middle bidegree per total covers all of them. The promising obstruction is that kernels for fixed second-row exponents may lift separately but fail to satisfy the equations coupling them.",
  "hypothesis": {
    "idea": "Test r=(0,0,0,1,2) at bidegrees (8,7) and (9,9), in that order. Look for a rank increase when mixed derivatives couple fibers with different column cutoffs.",
    "why": "Fix the second-row exponent vector u. A column of total degree r_j+3k_j can carry u_j exactly when k_j>=c_j=max(0,ceil((u_j-r_j)/3)). Shifting k_j by c_j reduces the pure first-row equations to a small one-row system with effective weights r_j+3c_j. Mixed derivatives couple different u, hence different effective weights; the one-row results do not settle that compatibility.",
    "compute": "In divided powers, eliminate the pure first-row equations fiber by fiber, then impose all remaining D_(3s-h,h) with h>0 on the surviving coordinates. Use all 1<=s<=(N-3)/3 at q=0. Screen at q=1 modulo 65537, splitting by S3 if needed. For a discrepancy, certify the exact classical rank R and give row and column indices of an (R+1)-minor of the original q=1 matrix with nonzero determinant residue. If ranks match, use the pencil lift test on surviving kernels; a matching specialization alone does not establish formal equality."
  }
}
