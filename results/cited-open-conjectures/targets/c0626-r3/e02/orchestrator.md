{
  "action": "deepen",
  "reason": "Test a mixed-prime group at the tight boundary kn=D(G). Unlike the large binary lift search, this case has a necessary condition that can be exhausted first on a group of just nine elements.",
  "hypothesis": {
    "idea": "Search G=C₂⊕C₆²≅C₂³⊕C₃² at k=2. Here D(G)=12, so a 23-term sequence with no 12-term zero sum would refute the conjecture. Allow different C₃² labels within each C₂³ fibre.",
    "why": "Pair terms within each binary fibre, leaving one singleton in each odd-sized fibre. If h fibres are odd, this gives (23−h)/2 pair sums in C₃². Six pair sums totaling zero give a 12-term witness. Since s₆(C₃²)=10, only h=5 or 7 can fail, and the resulting nine or eight pair sums must avoid a six-term zero sum for every pairing. Up to affine binary symmetry there is only one odd-fibre mask for each h.",
    "compute": "Enumerate all eight- and nine-term multiplicity profiles on C₃² with no six-term zero sum. Use the survivors to constrain the original fibre multiplicities: prune whenever any within-fibre pairing produces six zero-summing pairs. Test surviving sequences by full indexed DP, since a 12-term witness need not be a union of pairs. For a hit, report the 23 terms, the exact coefficient F(12,0)=0, and the exact Davenport constant justification."
  }
}
