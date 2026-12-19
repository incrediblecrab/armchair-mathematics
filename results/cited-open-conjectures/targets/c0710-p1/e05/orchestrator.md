{
  "action": "deepen",
  "reason": "The four-hit seeds rarely produced a fifth hit. The close-pair search is exhaustive, and a divisor bound can discard whole families of steps before any pairs are enumerated.",
  "hypothesis": {
    "idea": "A first win must survive a root-spacing bound for every divisor of the reduced step. Use that bound to focus the search on steps with no large, sparsely populated divisor.",
    "why": "For b dividing q, let R(b) be the number of roots of 1 modulo b. A primitive square residue has exactly R(b) root classes. Among k increasing positive roots, some class contains at least ceil(k/R(b)) roots, so the extreme roots differ by at least L=b·floor((k−1)/R(b)). Their squares therefore differ by at least L(L+2). Reject (q,k) if this exceeds q·(H(k)−1) for any b dividing q.",
    "compute": "First check the published N≤52 result against the stated definitions. If it applies, start at k=13 since H(12)=51 and H(13)=57; otherwise start at 5. Sweep 262144<q≤1048576 and k≤R(q), applying the divisor test first. For surviving k, factor qd for every 1≤d≤floor((H(k)−1)/(k−1)) to recover every possible close pair. Test windows containing that pair, including period crossings. Certify a win by reporting q, a=w², N=H(k), and k distinct indices n<N with exact roots of a+qn; otherwise report the completed cutoff."
  }
}
