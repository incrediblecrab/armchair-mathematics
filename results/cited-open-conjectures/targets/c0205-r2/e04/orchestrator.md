{
  "action": "deepen",
  "reason": "At k=3, n=12, the p=1 case has exactly 43 arcs and only one degree choice after fixing F and H: which high-indegree vertex has indegree 5. This makes an exact search cheaper than the p=0 cases.",
  "hypothesis": {
    "idea": "Test whether the 12 heavy arcs of a p=1 candidate can all be critical in one strongly 3-connected completion.",
    "why": "Up to reversal, |X|=5 and |Y|=6. Exactly 16 arcs from high tails enter Y and 12 belong to H, so all seven high tails have outdegree 4. The six high heads receive 12 arcs from H and 13 from X, so one has indegree 5 and the rest have indegree 4. Once that head is fixed, the unknown arcs form two independent bipartite graphs with prescribed degrees.",
    "compute": "Enumerate the 13-copy heavy trees and two-edge matchings F up to symmetry, marking the two copies of z and forbidding the loop zz. For each exceptional head and heavy arc e, enumerate cuts (A,B) after two vertex deletions where e is the sole fixed A→B arc. Forbid all further A→B arcs and test both residual degree problems by bipartite matching. Reject if any e has no feasible cut. For survivors, require one shared completion satisfying a witness cut for every heavy arc and strong connectivity. For any hit, retain the arc list, degree pairs, reachability for all 79 deletion sets of size at most two, and a separating set for each of the 43 arc deletions."
  }
}
