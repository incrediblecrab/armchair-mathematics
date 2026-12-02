{
  "action": "deepen",
  "reason": "The 216 nonfixed rank-four pairs where covers miss every eligible positive witness are the strongest leads. A two-rank extension can erase the old witness on one step and a replacement on the next, so a failed intermediate top is not grounds for pruning.",
  "hypothesis": {
    "idea": "Keep J={c,d} and x fixed. Starting with the single-witness pairs among the 216, test previously unexamined maximal tops U above w at length gains r=1,2,3, prioritizing those beyond the earlier radius-two search.",
    "why": "Let A_U(v) count reflections taking v into I_U minus I_w. Then q_U(v)=q_w(v)+A_U(v)-r. Thus x and every old eligible endpoint v must satisfy A_U(v)=r-q_w(v). In particular A_U(x)=r, so at most r new reflection neighbors of x can require eligibility checks.",
    "compute": "For each target gain r, prune an intermediate top u only if A_u(v)>r-q_w(v) for x or an old eligible endpoint: these counts cannot decrease. Do not require intermediate defects to vanish. At a surviving maximal U, test the exact equalities, check every new eligible neighbor, and independently search [x,U] for a positive vertex z. Certify any hit with explicit words for x,z,U, all eligible upward endpoints, and their full reflection degrees."
  }
}
