{
  "action": "deepen",
  "reason": "The two-sheet exclusion fixes one ten-vertex template. Instead, test every order-12 digraph with a fixed-point-free involution at k=3, without assuming its six-vertex quotient is simple or strongly 3-connected. The degree and forest bounds reduce this entire class to one profile.",
  "hypothesis": {
    "idea": "A counterexample has six outdegree-3 vertices X and six indegree-3 vertices Y. Its ten heavy arcs form two copies of a bipartite tree, exchanged by the involution; its four X→Y arcs form a matching.",
    "why": "The involution makes x,y,p,q,h even. No heavy-tree component can be invariant: an involution of a tree fixes a vertex or preserves an edge, and it cannot exchange the tail and head of a heavy arc. Thus h≤12+p−2. Combining this with h−q≥max(x,y)+4p, x,y≥4, and q≥3 when p=0 forces (x,y,p;q,h)=(6,6,0;4,10). Equality gives every X vertex indegree 4 and every Y vertex outdegree 4. The two forward arc orbits must use distinct tail and head orbits, since otherwise they could not contain the required 3-matching.",
    "compute": "Choose one heavy component as sheet zero. Enumerate the 81 labeled spanning trees of K₃,₃ and at most 72 signed forward matchings per tree. Complete only X→X and Y→Y arcs, allowing an arc to a vertex’s sheet mate; each side has at most 10³ choices before enforcing the opposite degree sums. Require private cuts jointly for the five heavy arc orbits. For a survivor, output the 12 row masks, verify strong connectivity for all 79 deletion sets of size at most two, and give a separator after deleting one representative of each of the 21 arc orbits. The involution transports those witnesses to all 42 arcs."
  }
}
