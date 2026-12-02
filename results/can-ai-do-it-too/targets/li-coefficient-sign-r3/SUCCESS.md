Verifier confirmed a counterexample.

CONSTRUCTION:
Take a vertex c. For each L in (15,12,2,1), add distinct vertices v[L,1],...,v[L,L] and edges c–v[L,1] and v[L,i]–v[L,i+1] for 1≤i<L. Add no other edges. This tree has n=31, maximum degree 4, and exactly one leaf adjacent to its unique degree-4 vertex.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "The spider with leg lengths (15,12,2,1) refutes both quoted assertions. It is a 31-vertex CPET tree with [e_(3,2^14)]X_T = +7, and its unique degree-4 vertex is adjacent to exactly one leaf.",
  "certificate": "Root the tree at the hub. For each subtree, record the root component size and the multiset of other component sizes. Keeping a child edge merges the two root components; cutting it closes the child component. These two choices count every connected partition exactly once. The computation counted 1,073,741,824 edge-cut sets and realized all 6,842 independently enumerated integer partitions of 31, with none missing. For the coefficient, evaluate proper colorings with weights (1+t, -1+t, -2t) modulo t². Then e1=0, e2=-1, e3=2t, and all higher e_k vanish. By degree, only e3·e2^14 survives, with value 2t. For each fixed root color, multiply its weight by the product over children of their sums over the other two colors. The three hub-color contributions were (1+7t, -1+7t, 0), totaling 14t, so the coefficient is 7."
}

