{
  "action": "team",
  "reason": "Split the three remaining order-11 profiles across three searches. Each forces a spanning heavy tree, and the (4,7,0) case has a new restriction on branching. An exhaustive search here can distinguish an excluded profile from one where sampling merely found nothing.",
  "hypothesis": {
    "idea": "At k=3, none of (4,7,0) with q=3, (5,6,0) with q=4, or (5,5,1) with q=2 admits a single completion that makes every heavy edge critical.",
    "why": "In (4,7,0), fix a reverse three-matching M. A B-tail of heavy degree three has at least two edges outside M. For either edge, its other two heads exhaust S. The pure-X bounds then force X to be exactly the four B vertices unmatched by F: three vertices would force a heavy four-cycle, and at size four every B vertex outside X needs an F-predecessor. Intersecting the two forced separators shows that the other three vertices of X are leaves at the tail’s third head. In (5,5,1), deleting the two F-tails forces an unmatched A vertex to enter C; deleting the two F-heads forces C to enter an unmatched B vertex. Thus both heavy copies of C have degree at most three.",
    "compute": "Enumerate (F,H) up to relabeling in each profile. For every heavy edge, list its possible sole-crossing cuts. Choose cuts jointly: pool their forbidden arcs and prune whenever the remaining A-outgoing or B-incoming degree requirements are infeasible by bipartite flow. Do not count separately feasible cuts as a certificate. For any completed candidate, output its arc list, verify forward and reverse reachability for all 67 deletion sets of size at most two, and give a separator after each arc deletion."
  }
}
