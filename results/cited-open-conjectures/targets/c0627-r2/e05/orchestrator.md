{
  "action": "deepen",
  "reason": "Nine points are the smallest unresolved support at q=9, r=k=5. The rank-three kernel makes an exhaustive lift test practical to attempt: each projective direction sees only 243 of the 3^15 possible lift states.",
  "hypothesis": {
    "idea": "Every nine-point support with total multiplicity 85 admits a 45-term zero sum. Search for exceptions by requiring a lift to miss in all 13 projective directions simultaneously.",
    "why": "Normalize three kernel rows to the identity and choose a reference lift W₀ whose rows sum to zero. Every lift is W=W₀+3E(X), where X is a 5×3 matrix over F₃ and E appends the determined negative-sum row and inserts zero pivot rows. For z=a+3v, Wz mod 9 depends on X only through Xa∈F₃⁵. Thus all lifts with the same Xa can be tested together, for both signs of a.",
    "compute": "Enumerate reduced kernels and deficit allocations up to permutation for B=2,3. First test z=3v. For each surviving case and each of the 13 directions a, tabulate the shifts Xa for which every z=±a+3v misses the residual caps or the length window [45−9B,45]. Join the miss tables on three independent directions with the smallest product of table sizes; their shifts determine X. Filter against the other ten directions. Only for surviving lifts enumerate block allocations b and all 729 kernel residues x, using h_i=b_i−1{x_i>c_i}: x works exactly if all h_i≥0 and (45−Σx_i)/9 is an integer in [0,Σh_i]. For any all-residue miss, reconstruct the explicit sequence and independently compute its indexed coefficient before claiming a counterexample."
  }
}
