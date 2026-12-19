{
  "action": "deepen",
  "reason": "At 7, six hit indices distinct modulo 7 force a putative progression into just two residue disks on a genus-two curve. Isolating the known point in each disk would exclude every mask containing those six indices, at any height.",
  "hypothesis": {
    "idea": "Some sextuples in the 46,812 remaining masks admit a rank-at-most-one Chabauty exclusion using only the two disks at infinity.",
    "why": "For six hits S, x=a/q and y=∏r_i/q³ satisfy y²=∏(x+i). If x were 7-integral, the nonzero residues x+i would all have the same quadratic character because q(x+i)=r_i². Six distinct residues leave at least five nonzero, but either character class has only three. Thus the point reduces to one of the two infinities, and distinctness also gives good reduction.",
    "compute": "Budget 30 runs. Rank eligible sextuples by uncovered masks per isomorphism class. For each, certify a Jacobian rank bound by 2-descent. When rank is at most one, compute a primitive annihilating differential and test whether it is nonzero modulo 7 at infinity. If so, its Coleman integral has only the known zero in each disk: record the certificate and remove exactly those masks. Report distinct coverage; do not count failed rank or differential tests as exclusions."
  }
}
