{
  "action": "deepen",
  "reason": "At (5,6), a red K₄ gives a separator that constrains both sides of the 25-vertex search. Its existence needs no computational lemma: without a red K₄, Turán’s theorem forces at least 92 blue edges, while AP₆ peeling permits only 90.",
  "hypothesis": {
    "idea": "Choose a red K₄ Q whose least vertex p is as large as possible. The suffix strictly after p is red-K₄-free, and the prefix strictly before p has at most four vertices that start a blue AP₄ entirely within that prefix.",
    "why": "Let A be those starts. Every b in A needs a blue neighbour in Q, or Q together with b is a red K₅. But no q in Q can have two blue neighbours a<b in A: if b,e,c,d is a blue AP₄ with b<c<d<e<p, then a,q,b,e,c,d is a blue AP₆. Thus each q covers at most one start. In fact, if bq is blue, q has no earlier blue neighbour at all.",
    "compute": "Split the exact 25-vertex SAT instance by p and the other three positions of Q. Force Q red, forbid red K₄ strictly after p, and encode the prefix starts and their coverage by Q. Keep the original forbidden-copy clauses; no 87-edge lower bound is needed. A SAT mask must have zero forbidden copies by direct enumeration. Checked UNSAT proofs for every branch, together with the verified 24-vertex colouring, would certify R_ord(K₅,AP₆)=25 rather than 26."
  }
}
