{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test a family of quadratics where flipping one bit changes a term at every scale. Unlike disjoint block squares, this family has overlapping blocks, but its edge statistics still admit an exact recursion. The target is growth with tree depth, not a finite violation of the sharp constant.",
  "hypothesis": {
    "idea": "On a complete binary tree with n=2^h leaves, let S_B be the sign sum below node B and set q=t+Σ_B a_{level(B)} S_{B.left} S_{B.right}, summing over internal nodes. Number levels from 1 at the parents of leaves. Start with signed dyadic weights |a_l|=2^{-⌊(l−1)/2⌋}: the sibling sum at level l has variance 2^{l−1}, so every scale contributes comparable variance to a leaf increment.",
    "why": "The unresolved possibility is that arithmetic ties or near-ties at several scales reinforce crossings at one threshold. Tree symmetry makes every coordinate equivalent. For g=sgn₀(q), let ρ=Pr(g≠0), e=Pr(g(X)≠0,g(X′)=0), and o=Pr(g(X)g(X′)=−1), where X′ flips a fixed leaf. The normalized translated-cascade score is exactly √n(e+o)/(2(ρ+e)); unbounded growth would suffice for notP.",
    "compute": "Recursively tabulate integer counts for (S_B,Q_B), where Q_B is the polynomial contribution below B. On the marked leaf’s ancestor path, retain both original and flipped states and merge each with the same unaffected sibling. Sweep thresholds at and between attained energies, keeping ties separate. Compare optimal scores over depths and level-sign schedules; if growth appears, extract a repeatable schedule and prove a recurrence lower bound before attempting the Lean cascade lift."
  }
}
