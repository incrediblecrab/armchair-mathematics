{
  "action": "deepen",
  "reason": "The affine A₂ near miss has only one eligible positive neighbor, and its label is nonsimple. Testing arbitrary tops lets both interval boundaries vary independently. An exact feasibility test can find a counterexample or rule out the entire type without a length cutoff.",
  "hypothesis": {
    "idea": "Some affine A₂ interval has x ≤ z ≤ w with q_w(x)=0<q_w(z), but every upward reflection neighbor of x retaining D=D_R(x)∩D_R(w) has defect zero.",
    "why": "For prefix p∈{1,2,3} and residue r∈{0,1,2}, set H_i(u)=1+floor((u_i−3[i>p]−r)/3). At threshold 3h+r the affine rank is Σ_i max(H_i−h,0). The three heights have fixed sum, so comparison at every h is equivalent to comparing just their maximum and minimum. Thus u≤w gives coordinate bounds L_i(w)≤u_i≤U_i(w) on valid windows.",
    "compute": "Split by window residues and encode x≤z≤w. For each a<b, count all integers k satisfying L_a≤u_b+3k≤U_a and L_b≤u_a−3k≤U_b; sum the three counts for the full degree d_w(u). Impose d_w(x)=ℓ(w)<d_w(z). For each pair universally exclude a k giving y=R_ab(k)x with x<y≤w, D⊆D_R(y), and d_w(y)>ℓ(w), including the affine descent in D. This is Presburger feasibility. For a model, independently enumerate the full interval and tabulate every eligible neighbor and degree; report exclusion of affine A₂ only if every residue branch is proved infeasible."
  }
}
