{
  "action": "extremes",
  "reason": "The tie at d=3 makes small complement size d=|D| a natural place to look. The two-witness obstruction now gives a way to search d=4 and 5 at all cyclic orders, without a generator cap.",
  "hypothesis": {
    "idea": "Anchor a two-point omission {0,h}. Every strict winner for d≥3 must contain such a pair after taking downward closure and translating: a family with only empty and singleton omissions has at most |D−D|+1 ≤ d(d−1)+2 ≤ 2^d members.",
    "why": "The anchor must lie in at least three distinct hosts. Thus m=|D∩(D+h)| ≥ 3|Stab(D)|. Along cycles of addition by h, D consists of full cycles and exactly d−m non-full runs. For d=5 this leaves at most two non-full runs, even when h is not a unit. Every omission in the family lies in the union P of the hosts containing the anchor.",
    "compute": "Enumerate these run shapes for d=4, then 5, including full cycles. Handle unbounded offsets by classifying equalities between three-term sums of elements of D: since P⊆D−D, these determine the traces on P of every host meeting P. For each type, optimize over omissions in P, testing each pair's union against all hosts, not just anchor hosts. For any strict win, realize the type at explicit n,D and return the family size and a host shift for every pair of maximal omissions, including self-pairs."
  }
}
