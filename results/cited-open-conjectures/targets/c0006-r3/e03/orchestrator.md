{
  "action": "deepen",
  "reason": "(5,6) has the smallest unrestricted target among the three near misses. Its 22-vertex witness gives a lower bound, so a decisive SAT result on 23 vertices yields either a counterexample or the exact value for this pair.",
  "hypothesis": {
    "idea": "There is a colouring on 23 vertices avoiding red MC₅ and blue AP₆. Use the 22-vertex witness as a solver hint, but do not fix any of its edges.",
    "why": "Both forbidden copies split into independently testable pieces. A red MC₅ consists of two increasing red two-edge paths a→c→e (with one intermediate vertex on each segment) and a red closing edge ae. A blue AP₆ on a<b<c<d<e<f has middle edge be; its outer edges af,bf and inner edges ce,cd use disjoint ranges, so any outer witness combines with any inner witness.",
    "compute": "Encode P(i,j) for an increasing red two-edge path from i to j. For every a<c<e, forbid P(a,c) ∧ P(c,e) ∧ red(a,e). For each b<e, force O(b,e) whenever some a<b<e<f has af,bf blue, and force I(b,e) whenever some b<c<d<e has ce,cd blue. Forbid O(b,e) ∧ blue(b,e) ∧ I(b,e). Solve without symmetry or extension assumptions. If SAT, output the edge bits and independently count forbidden copies over all 33,649 five-tuples and 100,947 six-tuples; both counts must be zero. If UNSAT, check the proof and recheck the 22-vertex witness before concluding R_ord(MC₅,AP₆)=23."
  }
}
