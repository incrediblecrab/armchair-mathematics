Verifier confirmed a counterexample.

CONSTRUCTION:
Take one hub H. For each L in {15,12,2,1}, create distinct vertices v(L,1),...,v(L,L), add H--v(L,1) and v(L,i)--v(L,i+1) for 1≤i<L, and add no other edges.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "The spider with arm lengths 15, 12, 2, 1 refutes both quoted statements. It is CPET on 31 vertices, and [e_(3,2^14)]X_T = 7 > 0. Its hub is the unique degree-4 vertex, and its only leaf neighbor is v(1,1).",
  "certificate": "Root the tree at the hub. Count edge cuts by states (a,P), where a is the size of the root component of the current subtree and P is the multiset of other component sizes. Start each vertex at (1,empty). When merging a child state (b,Q), keeping the joining edge gives (a+b,P∪Q); cutting it gives (a,P∪Q∪{b}). Use multiset unions and add the product of the state counts to each result. At the hub, record the type P∪{a}. This counted all 2^30 cuts; their types matched all 6,842 independently enumerated integer partitions of 31, with none missing. For Theorem 2.3, a type with r parts contributes only if it has exactly one odd part d≥3. Each even row has brick weight 2; the odd row has total weight 3+2((d−3)/2)=d. The signed weight per cut is therefore (−1)^(15−r) d·2^(r−1). The exact sum is 65,632,967 − 65,632,960 = 7."
}

