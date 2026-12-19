{
  "action": "deepen",
  "reason": "Search for one cap rather than two compatible ends. A cap with the right blocker certificates can be joined to its arc-reversed copy without searching over seam permutations. Start beyond the reported chamber exclusions at order 10.",
  "hypothesis": {
    "idea": "For k=3, seek a strongly 3-connected digraph H whose only (3,3) vertex is r. Require every heavy arc of H−r, with degrees measured in H, to have a blocker of at most two vertices avoiding r. Delete r from H and from an arc-reversed copy. Add p→p′ for each p→r and q′→q for each r→q, where primes denote the copy.",
    "why": "The splice preserves every surviving degree and leaves no joint. Each direction across the seam is a three-arc matching, so deleting the other two tails certifies each seam arc. A root-avoiding blocker lifts because any excursion through the copy projects to a walk through r. For connectivity, if two deletions split across the halves, each half remains strong and both matchings retain an arc. If all deletions lie in one half, the intact opposite half supplies every passage through r.",
    "compute": "Search H with 11–15 non-root vertices, branching on the overlap of the three in- and out-neighbors of r. Enforce root-avoiding sole-crossing cuts only for heavy internal arcs; light arcs already have degree certificates. For any hit, output the spliced adjacency list, all degree pairs, intact strong-connectivity checks for every deletion set of size at most two, and a blocker with a failed reachability pair for every arc."
  }
}
