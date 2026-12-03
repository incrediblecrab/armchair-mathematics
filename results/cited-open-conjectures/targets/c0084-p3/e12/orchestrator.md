{
  "action": "deepen",
  "reason": "The E₈/D₇ screen exhausted all 2,160 tops but only at the floor. Its one decisive floor pair had a unique detector. The same orbit is small enough to test every start at every top exactly, without enumerating W(E₈).",
  "hypothesis": {
    "idea": "An off-floor start in E₈/D₇ has a positive witness but no eligible positive neighbor.",
    "why": "A reflection can reach a positive coset without sending the start to its maximal representative. The orbit calculation can track these two conditions separately for every reflection, rather than assuming a projected edge is eligible.",
    "compute": "For each orbit point a, store its minimal representative u_a and put X_a=u_a w_J. For each top b, form B_b={a:u_a≤u_b} by Bruhat comparison. For a∈B_b compute the full degree d(X_a)=42+#{t∈T:ta≠a and ta∈B_b}; the 42 fixing labels are the positive-root reflections of D₇. Mark P_b={a∈B_b:d(X_a)>ℓ(X_b)}. Search for a zero-defect a below some p∈P_b such that no reflection t satisfies all three tests: ta∈P_b, ℓ(u_ta)>ℓ(u_a), and t u_a=u_ta. The last equality tests maximality at the actual endpoint. For any hit, output reduced words for start, top and witness, and independently recount all 120 labels at the start and each eligible neighbor."
  }
}
