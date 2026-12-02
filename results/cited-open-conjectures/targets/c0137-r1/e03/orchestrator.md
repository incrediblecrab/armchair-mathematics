{
  "action": "deepen",
  "reason": "The untested q-lift in (15qL,30qL) admits a finite search: a Mahler-measure bound can exclude every prime q≥3000 at once, conditional only on base irreducibility. A reducible base is already a counterexample because E_q has no cyclotomic factors.",
  "hypothesis": {
    "idea": "Test whether a root α of irreducible E_q is a q-th power in Q(α). If so, use L=q: the sum at (15q²,30q²) is 2E_q(x^(2q)), and the minimal polynomial of a q-th root of α supplies a proper factor of E_q(x^q).",
    "why": "Write d=4(q−1). The coefficients of 1/Φ₁₅(x)=(1+x+x²)(1−x⁵)/(1−x¹⁵) have absolute value at most 1. Since Φ₁₅ has seven terms, Φ₁₅(x^q)/Φ₁₅(x), and hence E_q, has coefficients bounded by 7. Thus log M(E_q)≤log(7√(d+1)). If α=β^q in Q(α), then β has degree d and q log M(β)=log M(E_q). Voutier’s lower bound gives log M(β)>(log log d/log d)³/4, contradicting the upper bound for q≥3000.",
    "compute": "Certify the cutoff by checking the inequality at 3000 and bounding its growth thereafter. For each prime 5<q<3000, compute Newton sums modulo q² and seek j with S_(qj)≠S_j mod q². A hit excludes the q-th power for an irreducible base; it does not certify base irreducibility. For survivors, factor E_q first, then test X^q−α over Q(α). Verify any split by exact multiplication at the original indices after cyclotomic stripping."
  }
}
