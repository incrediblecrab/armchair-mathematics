{
  "action": "deepen",
  "reason": "The unrestricted searches settled the tested complement sizes four and five. Size six is the next gap, and a dual binary certificate keeps the rank fixed at six as n grows.",
  "hypothesis": {
    "idea": "Test whether every six-point complement D in Z/nZ for 12 ≤ n ≤ 23 has maximum compatible hole-family size 64, starting with n = 14 and 21 to include the seven-point lifts.",
    "why": "If a six-row binary matrix has independent columns on every D+t, its kernel projects bijectively onto every B+t. Distinct words in a kernel coset therefore cannot agree on a translate of B. There are exactly 64 cosets, giving an upper bound attained by all holes contained in D.",
    "compute": "Enumerate affine representatives of D and try to construct the matrix, checking every translated minor exactly. For each unresolved D, search for 65 pairwise compatible holes. A unique-witness hole forces a principal family; otherwise branch on an anchor X of minimum witness count r ≥ 2 and retain only Y with |W(Y)| ≥ r and W(Y) intersecting W(X). Discard branches with fewer than 65 candidates, then run exact clique search. For any win, output D, the maximal holes, their exact down-closure size, and a covering shift for every pair of maximal holes, including self-pairs."
  }
}
