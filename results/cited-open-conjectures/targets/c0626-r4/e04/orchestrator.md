{
  "action": "deepen",
  "reason": "Resolve the nine remaining parity classes in C₂⊕C₁₆³. Here D=47 and k₀=3, so two maximal atoms have exactly the required length 94. An exact exchange test costs only 8,192 group-element checks per lift.",
  "hypothesis": {
    "idea": "Some lift M of a remaining parity class makes the union of the standard basis atom A and its image M(A) avoid every 48-term zero sum.",
    "why": "Let w(x) sum the least nonnegative coordinate residues and let v=(1,1,1,1). The attainable lengths of subsequences of A summing to x are exactly F(x)={w(x),1+w(x−v)}, according to whether the extra term v is used. Starting with all 47 terms of A, a 48-term zero sum exists exactly when one can remove a subsequence and add one from M(A) with the same sum and one more term: b−a=1 for some x, b∈F(x), a∈F(Mx).",
    "compute": "Search automorphism lifts in each class by constraint generation. For each proposed M, scan all x; a witness x imposes the constraint b−a≠1 for every b∈F(x), a∈F(Mx) on all subsequent lifts. Exhaustion excludes the class. For any survivor, publish M and independently compute the indexed N₄₈ by subset dynamic programming on the explicit 94 terms; only N₄₈=0 certifies a counterexample."
  }
}
