{
  "action": "deepen",
  "reason": "The evidence favors (2). The remaining unaudited step is whether each predicted exponent is a genuine lower bound on the determinant’s order of vanishing. Another matching specialization would not settle that.",
  "hypothesis": {
    "idea": "For every proper cyclic flat K with |J|>1, J=I\\K, the unbounded Varchenko block has corank at least β(N/K)μ⁺((N|K)*) over each residue field b_J=±1.",
    "why": "This bound supplies the multiplicities needed by the divisibility proof. The critical columns are unbounded full topes whose restriction to J is not a tope of N/K; checking only genuine tope columns would leave a gap.",
    "compute": "Audit the bound symbolically for arbitrary K and both signs. For H=M|(K∪{g}), prove normal crossing descends by covector lifting and derive its bounded count as T_{N|K}(0,1), including K=∅. Construct the product-indexed unbounded rows by covector composition. For each unbounded column with bounded H-restriction, show its infinity witness vanishes on K, then use its proper zero set in J to write the column pairing exactly as a combination of genuine N/K tope pairings. Verify every inverse used survives b_J=±1 and exhibit the nonsingular C⊗Id minor certifying row independence. Distinguish any failure of this construction from an actual determinant counterexample."
  }
}
