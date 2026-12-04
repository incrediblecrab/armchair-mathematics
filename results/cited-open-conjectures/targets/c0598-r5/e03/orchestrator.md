{
  "action": "deepen",
  "reason": "At k=5, a losing two-cop opening on a dominating induced P3 forces a specific six-vertex configuration. This gives a smaller search than the unrestricted C6 templates, and domination ensures that no unnamed robber can be invisible to the entire seed.",
  "hypothesis": {
    "idea": "Every connected P5-free graph with a dominating induced path a-b-c is two-cop-win. By the Bacsó–Tuza theorem, proving this would leave only the dominating-clique case at k=5.",
    "why": "Open at a,c. A surviving robber y must see only b on the path. Moving a to b forces a reply x seeing only a; alternatively, moving c to b forces a reply z seeing only c. Both replies must be neighbors of the same y. Moreover xz is an edge, since otherwise x-a-b-c-z is an induced P5. Thus x,y,z form a triangle with exactly the spokes ax,by,cz to the path.",
    "compute": "Start with this forced seed. Enumerate robber neighborhood masks meeting {a,b,c} that preserve P5-freeness, and retain a move between masks only if adjacent representatives preserve P5-freeness. Include passes and named-vertex occupancy via true-twin copies. Run the two-cop safety fixed point with cops restricted to named vertices. If masks survive, park a guard at b: G−N[b] must contain an induced C4 or C5, since otherwise every residual component is chordal and one cop can clear it. Add that hole, allowing overlap with x,z, and repeat. Treat surviving masks only as necessary conditions; verify any explicit finite completion by exact induced-path search and unrestricted two-cop retrograde analysis."
  }
}
