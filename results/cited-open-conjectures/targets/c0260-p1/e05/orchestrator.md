{
  "action": "deepen",
  "reason": "The cubic (1,2^7) question is settled affirmatively. For (1^2,2^4), a bridge admits an exact eight-state description. This makes it possible to test arbitrarily deep trees of fragments, rather than sampling more three-lobe hubs.",
  "hypothesis": {
    "idea": "Nested bridge attachments may force two rooted fragments that cannot be joined by any of the six colors.",
    "why": "Give each fragment a temporary pendant edge at its root. Record whether that edge can be ordinary, and the minimum number of other strong colors incident at the root when the pendant edge is strong (0, 1, 2, or infeasible). Two fragments can join by an ordinary bridge exactly when both allow ordinary: their incident strong-color sets each have size at most two and can be renamed disjointly. A strong bridge is possible exactly when both minima are finite and sum to at most three, since only the three other strong colors are available. These are all conflicts across the bridge.",
    "compute": "Start with connected simple bridgeless cores on at most 12 vertices having degrees two or three and one to four degree-two vertices. Put one socket at each degree-two vertex; also include a singleton hub with three sockets. Reserve one socket as root, attach previously realized states at every other socket, and compute the output state by exact local coloring. Iterate to closure, retaining a smallest explicit witness for each state. Test every realized pair for an incompatible join. If one fails, expand it to an edge list and verify unrestricted coloring UNSAT with a checkable proof. If none fails, closure rules out every finite bridge tree over these cores, not just those of tested depth."
  }
}
