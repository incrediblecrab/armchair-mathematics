{
  "action": "deepen",
  "reason": "The seven-point search can be narrowed: a strict winner requires a nonzero shift h with |D ∩ (D+h)| ≥ 4. Thus it suffices to classify hosts with at most three partial runs along h, rather than all hosts containing a sum of two triples.",
  "hypothesis": {
    "idea": "Every seven-point complement D has maximum compatible omission-family size 128. Test the remaining high-overlap hosts without a modulus cutoff.",
    "why": "Suppose every nonzero shift overlaps D in at most three points. The nonzero overlap sizes sum to 42, so at most 14 shifts overlap D in exactly three points. Each eligible triple inside D needs two other hosts, and each such host accounts for only one triple. Thus each host contains at most 7 eligible triples, no eligible larger omissions, and at most 1+7+21+7=36 eligible omissions in total. A strict winner must contain an anchor triple X. Fixing a pair in X shows that X has at most three hosts by the same overlap cap; it needs at least three. Those three hosts cover the family and share all eight subsets of X, giving at most 8+3(36−8)=92 omissions.",
    "compute": "For overlap 4, 5 or 6, enumerate D as full h-cycles plus exactly 7−|D ∩ (D+h)| partial runs, retaining arbitrary offsets and gaps. Overlap 7 is trivial: D is a coset of the order-seven subgroup. For each run template, enumerate cyclically realizable pair-sum signatures and anchor triples; discard eligible pools of size ≤128. Refine surviving pools by triple-sum equalities and compute exact maximum cliques. For any clique larger than 128, reconstruct a finite modulus and give the maximal omissions, a host shift for every pair including self-pairs, and the exact downward-closure count."
  }
}
