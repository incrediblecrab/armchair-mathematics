{
  "action": "deepen",
  "reason": "At N=1024, the unresolved even-pair branches have pinned orders 128 and 256. The same row inequality would close both: each doubled row has at most two source rows, so its deficit can pay both surpluses.",
  "hypothesis": {
    "idea": "For m=128 and 256, let H,S be cyclic rows modulo m, both avoiding 111. Write T_d(R)={u : u,u+d∈R}. After translating S to absorb the doubling carry, the cube constraints require (T_d(H)+T_d(H))∩T_d(S)=∅ for d=1,2. Conjecture that |H|>5m/8 then implies 2|H|+|S|≤15m/8.",
    "why": "The search over heavy source rows has a useful exact parameterization. Successive zeros of H have cyclic gaps g∈{1,2,3}, with Σ(3−g)=2m−3|H|. This defect budget is at most 13 for m=128 and 29 for m=256.",
    "compute": "Test m=128 with |H|=81,…,85, then m=256 with |H|=161,…,170. For each h=|H| fix |S|=15m/8+1−2h exactly: any larger violating S can be trimmed. Split by cyclic gap pattern up to rotation and enforce both sumset constraints, including equal summands. Obtain a checkable UNSAT certificate for each excluded case. If feasible, retain the explicit row pair for a full N=1024 extension search; the pair alone is not a counterexample."
  }
}
