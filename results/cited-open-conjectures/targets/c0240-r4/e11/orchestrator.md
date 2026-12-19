{
  "action": "deepen",
  "reason": "Move to ten-point complements. The known ten-point tie in Z/21 was tested only under symmetry. A counting bound now eliminates every odd-order case with maximum nonzero overlap at most six, making an unrestricted search practical.",
  "hypothesis": {
    "idea": "Test whether symmetry-breaking families can exceed 1,024 holes for a ten-point D in Z/21 or Z/23. Any winner requires a shift h with |D∩(D+h)|≥7.",
    "why": "Write r_h=|D∩(D+h)|. In odd order, r_h=r_{−h} and the overlaps sum to 45 over shift pairs {h,−h}. If all r_h≤6, convexity packs that sum as seven sixes and a three. Thus, per anchor block, overlaps with other blocks count at most 590 incidences of subholes of size ≥3, or 308 of size ≥4. A winner needs a pair-hole, so its minimum witness count m satisfies 3≤m≤6. Each eligible subhole in an anchor block contributes at least m−1 overlap incidences. For m=3 the pool is at most 3·176+3·308/2=990. For m=4,5,6 the bound is 56m+590m/(m−1), below 1,024 for m=4,5. At m=6 it is 1,044, but the anchor contains at least two points: their four subholes were each counted six times. Subtracting 20 gives exactly 1,024.",
    "compute": "Enumerate affine classes with r_h≥7; along h, D has at most three runs besides full h-orbits. Search without imposing any symmetry on the holes. For each minimum-anchor pool above 1,024, first match conflicting pairs, then solve the remaining clique problem exactly. Certify a strict win by listing maximal holes, a covering shift for every pair including diagonals, and the exact size of their downward closure."
  }
}
