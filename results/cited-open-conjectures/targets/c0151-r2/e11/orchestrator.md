{
  "action": "deepen",
  "reason": "A strict vector coloring can sharpen the chromatic density screen for every bag weighting at once. For KG(9,2), the intersection Gram matrix gives parameter 9/2, so a violation requires density above 81/112; this already excludes the k=22 stress graph. Combine this screen with the labeling bound before enumerating more weight levels.",
  "hypothesis": {
    "idea": "On each of the 51 remaining 11-type templates, every weighting either passes the vector-coloring density bound or admits a four-labeling with h≥5f. Both screens remain valid after optional edge deletions: density decreases and h−5f cannot decrease.",
    "why": "Find Q with diagonal 1, zero on edges, and Q−J/k PSD. Lift it by repeating rows and columns over bags. Write A=P−N for its positive and negative parts, p=‖P‖²_F and q=‖N‖²_F. Since P=N entrywise off the edges, S=ΣQᵢⱼPᵢⱼ² is unchanged if P² entrywise is replaced by PN or N² entrywise. The Schur product theorem gives S≥p/k. Since Qᵢⱼ≤1 and tr(PN)=0, weighted Cauchy–Schwarz gives S²≤(p−S)(q−S). Thus p≤(1−1/k)(p+q)=(1−1/k)2m.",
    "compute": "For each saturated template obtain a rational feasible Q,k with k as small as practical and verify PSD exactly. On the simplex Σwᵢ=1, seek weights satisfying both (1−1/k)wᵀAw>9/16 and h(w)<5f(w) for every four-labeling. Add labeling constraints as needed; certify empty regions by rational quadratic bounds on simplex subdivisions. For any surviving rational weights, clear denominators and isolate the quotient's positive eigenvalues with multiplicities. Only a certified squared sum above 9n²/16 at clique number four is a counterexample."
  }
}
