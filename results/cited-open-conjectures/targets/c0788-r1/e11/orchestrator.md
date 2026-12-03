{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the n=16 exclusion assumes a decomposition into prescribed pairs. An order-two projection makes it feasible to test a different family exactly, with no pairing assumption and five unrestricted points.",
  "hypothesis": {
    "idea": "Test whether a 33-point avoiding set in C₁₆² can project onto at least 28 of the 32 cells (x,0),(x,1) under (x,y) ↦ (x,y mod 8). Choose one lift of each of 28 occupied cells as a core; the remaining five points can lie anywhere.",
    "why": "Write each core lift as (x,r+8z), with r,z in {0,1}. A 16-subset with projected sum zero must use eight cells from each row: taking all 16 from one row gives horizontal sum 8 mod 16. For eight cells from each row with combined horizontal sum zero, the lifted height is 8+8Σz mod 16. Thus the core avoids zero exactly when every such selection satisfies Σz=0 over F₂. One linear system describes all avoiding lifts of a given core.",
    "compute": "Enumerate the 35,960 four-hole masks up to symmetries that lift to C₁₆². In each row bucket the eight-cell subsets by horizontal sum mod 16. Match buckets t and −t; equate the bit sums within each matched bucket and across its two representatives. Enumerate the resulting nullspace. For each lifted core compute its exact subset-sum table D, then grow a five-point extension by rejecting it as soon as any nonempty subset T of the added points has D₁₆₋|T|(−ΣT)>0. Verify any survivor independently by direct counting DP on all 33 points. If none survives, report only the projected-family exclusion."
  }
}
