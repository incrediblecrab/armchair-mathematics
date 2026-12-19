{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the six-index search has a concrete gap: it tested reflections, not reciprocal symmetries. The latter also give elliptic quotients that can determine every possible slope without a bound on q.",
  "hypothesis": {
    "idea": "Target surviving 13-hit patterns at N=57 containing three index pairs with (i−h)(j−h)=d² for common rational h and nonzero rational d. For example, (0,35), (1,17), (2,11) have h=−1 and d=6.",
    "why": "For t=−a/q, six hits imply that f(t)=∏(t−i) is a rational square. The substitution u=(t−h−d)/(t−h+d) turns the reciprocal symmetry into u↦−u, so (1−u)⁶f(t)=H(u²) for a cubic H. A rank-zero certificate for either quotient v²=H(z) or w²=zH(z) leaves only finitely many candidate slopes.",
    "compute": "Enumerate pairings and prioritize six-shapes by coverage after intersecting the old cuts. For each certified rank-zero quotient, enumerate its rational torsion, lift z=u², and check the exceptional t=h−d separately. Recover each admissible progression and count its squares in every 57-term window containing the seed. A win needs 13 explicit square indices versus the benchmark’s 12; otherwise report only verified new exclusions."
  }
}
