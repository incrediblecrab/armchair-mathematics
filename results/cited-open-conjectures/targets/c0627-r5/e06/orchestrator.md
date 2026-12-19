{
  "action": "deepen",
  "reason": "The proposed parity obstruction gives a witness at k=r: from each of 2r packets take q/2 copies. For dyadic q this has length rq, and its sum is zero whenever the translated packet residues sum to zero in H/2H. The same boundary is worth settling at k>r without another support search.",
  "hypothesis": {
    "idea": "Exclude every dyadic P=2r sequence at k=r, and every q=4, P=2r sequence at k>r whose packet values affinely span the ambient group modulo 2.",
    "why": "In residue rank r, start with r−1 independent pair differences by the logged augmentation and pair the last two packets. If the differences are dependent, they span a hyperplane W and have a unique nonzero relation J. If the total residue is nonzero, J omits a pair. Choose a pair in J and a pair outside J in opposite W-cosets; such a choice exists because both cosets occur. Cross-pair their endpoints. Both new differences lie outside W, and their sum lies outside the span of the untouched differences, giving a full independent pairing. The existing switch proof then applies. Lower residue rank already meets the pairing cutoff.",
    "compute": "Verify the remaining q=4, k>r, zero-total case constructively. Here J uses every pair, so dropping any pair leaves a basis of W. Among the 4(k−r)+r extras, at least three lie on the same side of W. Drop a pair on the opposite side. The other r−1 lifted differences generate a subgroup K with quotient C4. Make three switches, each between a distinct extra and a copy of one dropped endpoint. Their quotient differences are odd, so their subset sums cover C4. The retained packet switches cover K. Together they select exactly 3r terms with sum σ(S), certifying a 4k-term zero-sum complement."
  }
}
