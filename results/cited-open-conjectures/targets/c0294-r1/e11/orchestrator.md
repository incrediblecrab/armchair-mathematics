{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. At c=5, k=3, the same 15-vertex obstruction test applies to all 41 unresolved sizes. Optimize the charge across those sizes rather than tuning one weight per epoch.",
  "hypothesis": {
    "idea": "A single absolute-score charge certifies (5,12,3) and extends to larger r. Start with w=(0,1,4,11,17,35,34) and threshold 40.",
    "why": "With exactly one |x|=4, the only newly subthreshold residual charges are 18, 20 and 22, by parity. With two, their signs must be opposite and the remaining scores contain at most two (+1,-1) pairs. The total positive score is then at most 6, below the reported end-cut minimum of 9, so only a Hall obstruction needs checking in that case.",
    "compute": "Check the seed against every root profile at r=12 and certify the newly subthreshold histograms. Then use an exact rational LP to maximize the margin below 40 over all root profiles on a prefix 12≤r≤R. For each candidate charge, test subthreshold histograms for a non-Hamiltonian realization; add each verified realization as an LP constraint and repeat. Find the largest certified prefix through R=52. Retain checkable certificates: a failed 15-vertex selection constrains the charge but is not a counterexample to the conjecture."
  }
}
