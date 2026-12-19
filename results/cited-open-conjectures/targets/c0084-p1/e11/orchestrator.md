{
  "action": "deepen",
  "reason": "The fixed-p search left exactly 355 + 16,413 − 97 = 16,671 seed–top pairs with the old witness excluded and zero defect at both x and p. Zero defect at p does not rule out positivity elsewhere above x.",
  "hypothesis": {
    "idea": "One of these pairs may have a positive vertex z above x even though every eligible upward reflection neighbor of x has zero defect.",
    "why": "The 97 replacement covers settled only the pairs where p stayed positive. An eligible positive neighbor settles a pair immediately; only pairs with no such neighbor need a search for z.",
    "compute": "Group by U and deduplicate (J,x,U). Compute degrees using all reflection edges in I_U. Discard pairs with an eligible positive cover, then those with an eligible positive longer jump. For each survivor, test whether x lies in the downward Bruhat closure of the positive coset maxima. For any hit, independently enumerate I_U by subwords and report J, x, U, z, their relevant degrees, and the complete eligible neighbor list with degrees. Otherwise report how many pairs each filter settled."
  }
}
