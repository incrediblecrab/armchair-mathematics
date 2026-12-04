{
  "action": "deepen",
  "reason": "Finish the 120 unresolved height-6 branches. The known nef classes of volume zero give linear cuts for bigness that can exclude candidates even when their heights are not coordinatewise comparable.",
  "hypothesis": {
    "idea": "Every nef candidate with Q<0 in the remaining 36 branches for (3,3,3) and 84 for (3,3,4) has V=0. Test this using curve classes computed from the known zero-volume divisors.",
    "why": "The freely extended Fano dual is realizable over the algebraic closure of F₂. Fix an integral ample A. For each integral nef Z of volume zero, take the largest k≤3 with deg(Z^k A^(4−k))>0 and put C=Z^k A^(3−k). Then Z·C=0, but every integral big nef D satisfies D·C≥1: by Kodaira's lemma D−εA is numerically effective-divisor equivalent for some ε>0, and a product of nef divisors has nonnegative degree on every effective divisor. This cut does not assume the conjecture.",
    "compute": "Compute the linear forms D·C exactly in the Chow ring and add D·C≥1 to the corrected branch search. Enforce the anchor-line lower bounds 1 for (3,3,3) and 2 for (3,3,4). For any survivor, check all 1,326 strict intervals, compute V exactly, and verify Q independently by LLPP. Count a branch as closed only with an exact exclusion; closing all 120 settles only the marked-triple slice at a=8."
  }
}
