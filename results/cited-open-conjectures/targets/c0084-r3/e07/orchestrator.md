{
  "action": "deepen",
  "reason": "For tops defined by commuting cuts, every positive witness is already positive for one cut or a pair. This gives an exact way to test whether a third cut can eliminate the sole detector seen in the Dₙ near-misses without eliminating the witness.",
  "hypothesis": {
    "idea": "Search for a counterexample with w_A=w₀∏_{i∈A}s_i, where A is pairwise commuting. Start from a one- or two-cut witness and add cuts that exclude every eligible positive neighbor while retaining x and the witness.",
    "why": "By the subword criterion, u≤w_A iff A⊆supp(w₀u). For admitted u, let R_i(u)={t∈T:i∉supp(w₀tu)}. Each R_i has size at most one by the coatom degree bound, and q_A(u)=|A|−|⋃R_i(u)|. Thus positivity means a missing repair or two identical repairs. Adding cuts cannot lower the defect of an admitted neighbor, and the required descents C_A=D_R(x)∖A only shrink. An existing detector must therefore be excluded from the interval itself.",
    "compute": "Exhaust all bottoms in D₆ and E₆, then D₇. For each seed with q_A(x)=0 and positivity above x, choose a positive C_A-neighbor y. Branch only on new cuts j commuting with A in supp(w₀x)∖supp(w₀y): every failing extension must contain one. Recheck all literal reflection neighbors after each addition, discard positive bottoms, and track witnesses independently by Bruhat covers. For any failure, output x,w_A,z,J=C_A and exact all-reflection degrees for x,z and every eligible neighbor."
  }
}
