{
  "action": "extremes",
  "reason": "Two disjoint 5-sums already force a 30-sum in any 58 terms of C₅⁷. Their unions realize every length 5i for 0≤i≤R, initially R=2. While R≤5, at least 33 terms remain. Lifting 33 of them to (g,1) in C₅⁸, whose Davenport constant is 33, gives a fresh 5j-sum with 1≤j≤6. If R+j≥6, use the reserved length 5(6−j). Otherwise j≤5−R≤R+1, so the attainable interval extends to R+j without a gap. This rules out every proposed ten-site relation code, regardless of its labels.",
  "hypothesis": {
    "idea": "Test 14 sites in C₅⁷, the smallest support not excluded by the reserve argument. Use 14 vertices of the Boolean four-cube as projections and three additional coordinates as labels.",
    "why": "On at most 13 sites, avoiding two homogeneous quintuples permits at most 4·13+5=57 terms. On 14 sites an avoider must have exactly one homogeneous quintuple. Removing it leaves 53 terms with site capacities at most four, hence total deficit three from 4·14. The deficit partitions 3, 2+1 and 1+1+1 give just seven profiles up to permutation when the quintuple site is distinguished. The Boolean projection ensures every 5-sum is homogeneous, so this family attains the one-reserve regime exactly.",
    "compute": "Start with three distinct non-coordinate binary linear forms on F₂⁴ as labels, interpreted in F₅. Test omitted vertex pairs and all inequivalent placements of the seven profiles. For each full-rank augmented matrix with columns (1,gᵢ), enumerate its 5⁶ kernel words. For each least-residue word u, the only possible pick vectors are u and u+5eₕ, where h holds the quintuple. Test length 30 and the capacities exactly. If no word fits, report the 14 labeled points and multiplicities and independently verify the indexed coefficient N₃₀=0."
  }
}
