{
  "action": "deepen",
  "reason": "Only five whole rows are certified. Scanning consecutive sizes can catch an isolated failure, while larger rows test whether the flattening right band becomes unstable after order six.",
  "hypothesis": {
    "idea": "A late iterate may first turn negative where an initially flat band develops a sharper local dip in log-concavity than its neighbors.",
    "why": "For a positive iterate a, set u_k=a_{k-1}a_{k+1}/a_k². Then (La)_k=a_k²(1-u_k), and the next ratio is u'_k=u_k²(1-u_{k-1})(1-u_{k+1})/(1-u_k)². Thus the largest u_k alone does not determine failure; its two neighbors matter.",
    "compute": "Batch exact counts with the Toda recurrence for every uncertified n≤512, then prioritize n=768 and 1024. Check every k at every order, with no order-six cutoff. Use outward-rounded ratio intervals for speed, switching to exact integer iteration wherever an interval touches 1. Retire a row once every u_k≤1/3. If u_k>1 at order j, report (n,k,j+1) and the three exact entries of L^jP_n whose central square is less than the product of its neighbors; independently reconstruct the needed initial counts from Gessel's determinant."
  }
}
