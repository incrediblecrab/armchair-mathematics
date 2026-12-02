[
  {
    "idea": "Use the spare coordinate at odd slack to switch between different intersection and omission thresholds. Test (n,p,q)=(27,2,2) on blocks X,C,Y of sizes 12,3,12.",
    "why": "The best product has the same measure at n=27 as at n=26. Three labeled coordinates allow a stronger test than assigning the spare bit to one side: two traces can share a 1 that pays for an intersection deficit, or a 0 that pays for an omission deficit.",
    "compute": "For each trace s⊆C require at least a_s ones in X and b_s zeros in Y, with thresholds in {6,7,8}. Enumerate the 3^8 tables on each side separately. Keep a table exactly when |s∩t|+max(0,a_s+a_t−12)≥2 for every s,t, including s=t; for b use |C∖(s∪t)| instead. Pair surviving tables and count Σ_s T(12,a_s)T(12,b_s), where T(m,h)=Σ_{j=h}^m binom(m,j). For this and the other tests use the exact product count P=max_{p≤m≤n−q} D(m,p)D(n−m,q), where d=m−((m−t) mod 2) and D(m,t)=2^(m−d)T(d,(d+t)/2).",
    "progress_signal": "The two eight-entry tables, their minimum common-one and common-zero counts, and a cardinality at least P+1 certify a counterexample. A completed sweep with maximum P rules out this switch."
  },
  {
    "idea": "Splice two products whose intersection blocks cross rather than nest. Test (36,3,5) and (44,4,8).",
    "why": "Two near-optimal products can each contain sets absent from the other. The question is whether more of these sets can be retained together than must be discarded for conflicts. This trade can be optimized by one minimum cut, without guessing which sets to drop.",
    "compute": "Take an optimal admissible intersection block X and a second block X' with |X'|−|X| in {−2,0,2} and both |X∖X'|,|X'∖X| between 1 and 5. Form the two Katona products. Group sets by their counts u_i in the four Venn cells of sizes d_i; a profile weighs Π_i binom(d_i,u_i). Keep common profiles. Between the two exclusive sides put a conflict edge exactly when Σ_i max(0,u_i+v_i−d_i)<p or Σ_i max(0,d_i−u_i−v_i)<q. Subtract the minimum weighted bipartite vertex cover from the union count.",
    "progress_signal": "A retained weight above P gives an explicit family: publish the cell sizes and retained profiles. Weight P certifies no profitable whole-profile exchange for that pair of products."
  },
  {
    "idea": "Add a cyclic family on a single rank to an optimal product at (62,12,12), then retain every product member compatible with it.",
    "why": "On seven coordinates the translates of {0,1,3} modulo 7 have at least one common 1 and two common zeros per pair. Block counts alone miss both guarantees. A seed using this geometry need not beat the product on its own; it need only add more sets than it displaces across all ranks.",
    "compute": "Choose an optimal admissible split X,Y with product cutoffs a=(|X|+12)/2 ones in X and b=(|Y|−12)/2 ones allowed in Y. Label a core C by residues modulo 7, with 0,1,2 in X and the rest in Y. A seed uses one translation orbit of 3- or 4-subsets on C and exactly i,j ones on X∖C,Y∖C. Sweep a−4≤i≤a+1 and b−5≤j≤b+1. Keep the core mask literal: for each pair of masks count common ones and zeros directly, adding the two bulk minima from the preceding profile formulas. Discard internally invalid seeds. For each valid seed S, count |S∖P₀| plus the number of compatible members of the starting product P₀ by binomial weights. Also test compatible pairs among the 24 best nontrivial seeds, counting their displaced members only once.",
    "progress_signal": "Report the orbit representatives, bulk counts, and exact numbers added and displaced. Since P₀ is optimal among products, added > displaced is the certificate; overlapping displacement without a positive net gain is not."
  }
]
