{
  "action": "team",
  "reason": "The k=1 case follows from Grötzsch’s theorem. For a graph of finite odd girth g≥7, the strongest applicable test is k=(g−3)/2. Search three complementary families, allowing nonuniform vertex weights so that a small obstruction is not hidden by the rest of the graph.",
  "hypothesis": {
    "idea": "Test small planar graphs of odd girth 7, nonuniform subdivisions of planar triangulations, and patches of 4-faces glued along shortest odd cycles.",
    "why": "Subdivisions allow systematic control of odd girth; 4-face patches can constrain how independent sets meet a shared odd cycle without introducing a shorter odd cycle.",
    "compute": "For each candidate, verify planarity and compute its odd girth g exactly. Search for nonnegative integer vertex weights w and compute the exact maximum independent-set weight M. Retain a graph only if k·Σw>(2k+1)M: in any (a:b)-coloring, summing the weights of the a color classes gives b·Σw≤aM."
  }
}
