{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search mixed pair–triple packings with mass above 9. A dimension-minimal witness must explain why fixing each rejecting singleton coordinate to one destroys packing mass. This gives a finite search without assuming symmetry of the Boolean function.",
  "hypothesis": {
    "idea": "Fix a menu ratio r=p/q and take a minimum-dimension witness with an optimal extreme packing on minimal blocks. Let h,e,t count its positive-weight singletons, pairs and triples. For every coordinate i other than the h accepting singletons, some supported block B not containing i must have B∪{i} rejecting. Otherwise fixing i=1 preserves the rejecting origin and projects every supported block to a nonempty accepting block without increasing any load.",
    "why": "At an accepting minimal B, all |B| deletions cross, so the menu permits at most floor(r(3−|B|)) rejecting extensions. Thus n≤h+h·floor(2r)+e·floor(r): triples cannot obstruct a projection. For r<1 this gives n≤2h≤6, impossible for mass above 9. At r=1, extremality gives h+e+t≤n, hence t≤2h; a mixed witness must have an accepting singleton.",
    "compute": "Mechanize the projection lemma first. Then enumerate r=1 supports with 1≤h≤3 and 1≤t≤2h, rejecting any support whose fractional matching optimum is ≤9. The pair graph has degree ≤3 by sensitivity at rejecting singletons and matching number ≤6−h by the seven-pair obstruction. These bounds also make the r>1 search finite. For surviving supports, impose the required rejecting extensions as SAT constraints before extending the labeling."
  }
}
