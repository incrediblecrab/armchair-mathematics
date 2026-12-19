{
  "action": "team",
  "reason": "The reported exclusions reach 19 planes in rank three, but they do not constrain rank four. Test the next rank-three size alongside two rank-four families where every candidate has an exact real realization.",
  "hypothesis": {
    "idea": "Test independently: the 20-plane rank-three types (1,7,12), (1,8,11), and (1,9,10); all spanning subarrangements of F4 up to Weyl symmetry; and H4 subarrangements invariant under a parabolic order-five rotation. In H4, require symmetry of the arrangement, not of its nice partition.",
    "why": "The F4 search so far covered only deletions of three to six planes. Both reflection families have a useful shortcut: restricting the full arrangement’s chamber sign vectors to the retained hyperplanes and deduplicating gives exactly the subarrangement’s regions.",
    "compute": "For rank three, apply the profile and owner bounds first; require exact coordinates for any survivor. For each realized candidate, certify independence by transversal determinants and the singleton condition on every nonempty localization. Only rank-many-wall bases can match the coefficient of t. For every such base up to proved symmetry, exhibit either a mismatching histogram coefficient or two separation masks with distinct minimal common upper bounds. Failure of safe deletion alone is not a counterexample."
  }
}
