{
  "action": "deepen",
  "reason": "Test tier (10,7) at scale 16 before enumerating lifts modulo 8. Its multiplicity ceilings total 644, only nine above 635. Since every ceiling is 15 modulo 16, all 1,800 placements have exactly the same 16-term packet capacities: seven 3s, three 2s and two 1s.",
  "hypothesis": {
    "idea": "Every rank-five (10,7) placement has either 4 or 20 homogeneous packets of 16 whose labels sum to zero modulo 4. These give a reserved 64-sum or a direct 320-sum, respectively.",
    "why": "The scale-16 test needs no lost-packet case split. It also separates the two light lifts: after fixing the heavy lifts, each constraint depends on neither light, one light, or only their XOR.",
    "compute": "Write each label modulo 4 as p_i+2b_i with binary vectors p_i,b_i. For L=4,20 enumerate packet counts 2d_i+δ_i within capacity, where δ_i,d_i are bits, Σd_i=(L−|δ|)/2 and Σδ_i p_i is even coordinatewise. For each mask δ, tabulate the forbidden values of XOR_{δ_i=1} b_i for an avoiding lift: they are (Σδ_i p_i)/2 + Σd_i p_i modulo 2. Normalize six affinely independent heavy labels to 0,e₁,…,e₅, leaving at most 2²⁰ heavy lifts per parity template. Filter these first with masks using no lights, then intersect the allowed sets for each light and their XOR. Report exact survivor counts. Only surviving modulo-4 lifts need a scale-8 test; a packet survivor alone is not a counterexample."
  }
}
