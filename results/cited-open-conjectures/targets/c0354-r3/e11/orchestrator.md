{
  "action": "deepen",
  "reason": "Search slack H=12 without assuming a product structure. The H=10 and H=8 results can prune this search directly: fixing one or two outer coordinates in a shifted profile gives a smaller-slack bound on an entire section, not just on individual profiles.",
  "hypothesis": {
    "idea": "Every boundary-free H=12 family has size at most the best product P. Test this with lower-slack section inequalities before branching on profile conflicts.",
    "why": "Let x_ab count selected middle words with a left omissions and b right inclusions. Keep d left and e right coordinates variable; fix the others with exactly r left omissions and s right inclusions. The prefix compatibility test implies |u∩v|≥a+a′ and |u∪v|≤12−b−b′. Thus, after dropping the fixed coordinates, each pair still has at least d+2r common points and at least e+2s points outside its union. The projected family has slack 12−2(r+s), so r+s=1 or 2 gives an H=10 or H=8 certificate.",
    "compute": "Discard boundary profiles using the even-slack containment lemma and apply the existing weight filter for M<3000; larger M are already excluded. For surviving pairs add cuts Σ_ab C(d,a−r)C(e,b−s)x_ab ≤ P(d+12+e,d+2r,e+2s), with r≤p−d, s≤q−e and invalid binomials zero. Start with d=p−r,e=q−s; separate violated smaller-section cuts as needed, using replayed lower-slack bounds or the exact one-sided bound for a zero threshold. Finish unresolved cases by exact conflict branching. For any strict improvement, return the selected profiles, check the prefix test on every pair including diagonals, and compare Σ_ab C(p,a)C(q,b)x_ab with P in integers."
  }
}
