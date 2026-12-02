{
  "action": "team",
  "reason": "Start with three complementary tests: look for the smallest violation, perturb a family attaining the bound, and search larger groups without assuming that family’s structure.",
  "hypothesis": {
    "idea": "A first violation may appear when lifting from modulus N to 2N: selecting just one of the two lifts of some residues could permit a net gain over a full preimage.",
    "why": "For n ≥ 3, all odd residues together with the residues 4 mod 8 attain density 5/8. Full preimages preserve density, so a smallest counterexample must split at least one lift pair.",
    "compute": "1. For N=2^n in increasing order, solve the exact Boolean feasibility problem at size floor(5N/8)+1, forbidding every distinct cube support, including those from repeated generators. Fix 1 in A by odd-unit symmetry. 2. At modulus 2N, start from full lifts of small extremizers and minimize the number of split pairs subject to beating the bound. 3. Independently search larger moduli at the target size by swaps minimizing the number of contained cubes. For any candidate, list A and compute the exact ordered-triple count C=sum_{x in A} sum_{y in L_x} |L_x ∩ (L_x−y)|, where L_x=A ∩ (A−x). Accept only C=0 and 8|A|>5N, with N the candidate’s modulus."
  }
}
