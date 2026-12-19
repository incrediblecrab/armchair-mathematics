{
  "action": "deepen",
  "reason": "The equal-sum test missed some masks. Three pairs with a common shifted product give a different exact obstruction: six required hits imply five simultaneous squares, so the existing complete quintet slope lists can be reused.",
  "hypothesis": {
    "idea": "Look for three disjoint hit pairs (i,j) satisfying (i−h)(j−h)=u² for the same rational h and nonzero rational u. For example, (1,36), (2,18), (3,12) have h=0 and u=6.",
    "why": "Put x=a/q, z=x+h, and t=z+u²/z. For each pair, z(t+i+j−2h)=(x+i)(x+j) is a rational square. Two more squares come for free: z(t±2u)=(z±u)². Thus the example forces a common square progression on the five shifts {−12,12,15,20,37}, not merely a square product.",
    "compute": "Filter the 41 boundary cases at N=56 by known exclusions, then enumerate shifted-product triples in the surviving masks. Normalize each induced quintet and apply complete slope lists, prioritizing quintets covering the most masks. Pull each allowed t back through z²−tz+u²=0, handle z=0 separately, and test the original hits at that single x. Report a counterexample only with integer a,q and 13 exact square identities; an unresolved quintet is not an exclusion."
  }
}
