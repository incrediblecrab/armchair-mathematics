{
  "action": "deepen",
  "reason": "Search for a collision caused by redistributing branches across one edge. A single product table tests arbitrary redistributions, not just the four-branch switches tried earlier, and reaches order 30 without enumerating all trees of that order.",
  "hypothesis": {
    "idea": "Two nonisomorphic trees can have the same stable specialization if cutting a marked edge gives equal products of the two side specializations and contracting that edge gives the same rooted branch multiset.",
    "why": "Write F=ps(X). Joining rooted sides (A,u) and (B,v) gives F(A)F(B) minus the contribution from colorings with equal endpoint colors. That subtracted contribution depends only on the multiset of rooted branches hanging off u and v: for common color i, the endpoints contribute q^(2i), and every branch independently avoids color i at its root.",
    "compute": "Enumerate all unrooted sides through 15 vertices. Within each total order, group unordered side pairs by F(A)F(B) at q=2 modulo 2^61−1. For ties between different side pairs, test root choices for identical combined branch multisets. Also cover ties from the same side pair without enumerating all joins: let M(A,u) be the branch multiset at u, and match signed differences M(A,u)−M(A,u′)=M(B,v′)−M(B,v) over inequivalent roots. For each match, construct both joins, discard equal canonical tree codes, and compare the exact polynomials (∏_{j=1}^n(1−q^j))F. Report a counterexample only with both edge lists and an exact zero difference."
  }
}
