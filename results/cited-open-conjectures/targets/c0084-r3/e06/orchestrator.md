{
  "action": "extremes",
  "reason": "The D₆ near miss, where 15 of 16 positive images lose maximality, has a coatom top: w=w₀s₄. At a coatom the defect is exactly zero or one, so the same failure mechanism can be tested without building large Bruhat intervals. The reported E₈ near-longest search excluded coatoms.",
  "hypothesis": {
    "idea": "An exceptional-type coatom may lose the last detector that survives in D₆. Test all nodes in E₆ and E₇, then E₈ starting at the branching node.",
    "why": "For w=w₀sᵢ and K=S∖{sᵢ}, order reversal gives W∖I_w=w₀W_K. Thus for u≤w, q_w(u)=1−#{t∈T : t(uλᵢ)=w₀λᵢ}, where λᵢ is the fundamental weight. The two weights are distinct, so their difference determines the only possible reflection. This makes both zero bottoms and positive images cheap to recognize exactly.",
    "compute": "First reproduce the D₆ sole detector. In E₆ and E₇ enumerate zero bottoms as x=w₀tp with p∈W_K and tλᵢ≠λᵢ; in E₈ start with K-maximal zero bottoms. Set J=D_R(x)∩K and test every literal upward reflection image in I_w for J-maximality and defect. Only if none detects, search above x for a positive witness; K-maximal witnesses suffice since lifting preserves defect and stays below w. For any hit, output reduced words for x,w,z and independently recount full reflection degrees for x,z and every eligible neighbor."
  }
}
