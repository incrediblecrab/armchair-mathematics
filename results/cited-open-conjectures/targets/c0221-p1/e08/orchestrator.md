{
  "action": "deepen",
  "reason": "The mixed-parity blocks already tie at several sampled parameters. A better counterexample search is the three-mark S₃ hook: unlike alternating marks, it allows two marks to collide; unlike symmetric cubic marks, it distinguishes which pair collides. One classical matrix can test many legal residue choices.",
  "hypothesis": {
    "idea": "Test whether a classical harmonic in the (2,1) mark symmetry fails to lift when some columns have residue 0, 1, or 2. Use four rows of multidegree (Σr_j+mB−3,1,1,1), with m≥3. Start with n=4, B=3,…,6, then n=5, B=3,…,7.",
    "why": "In divided powers, a basis state is a level vector b of sum B and an assignment of the three labeled marks to columns. Column j can hold at most r_j+mb_j marks. Thus the classical stack depends only on the capped profile min(r_j,3), while the deformation sees the actual residues. This separates the cost of computing a classical rank from the number of deformations tested.",
    "compute": "Restrict the source by the projector (1−(12))/2−Alt₃, with Alt₃ the normalized antisymmetrizer. Build the full positive-order stack: for each k=1,…,B and deleted mark subset S, differentiate the first row km−|S| times. From a feasible target at level b of sum B−k, column j contributes the source at b+k e_j with all marks of S restored to j, with entry 1+q(r_j+mb_j). Prioritize mixed capped profiles with classical kernel. Screen modulo 1009, varying q, m and uncapped residues; lift samples to integers with m>max r_j and the same caps and congruences. For any apparent jump, certify the exact classical rank R over ℚ and exhibit a nonzero (R+1)-minor modulo 1009 at the lifted integer q. That certifies a formal rank increase; a modular tie does not certify equality."
  }
}
