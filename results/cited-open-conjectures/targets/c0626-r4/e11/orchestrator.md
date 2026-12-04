{
  "action": "deepen",
  "reason": "Test whether 18 terms can certify a 12-sum for every lift of a projection modulo 2G. This targets high-diversity sequences in C₂²⊕C₄³ without enumerating their lifts. The research log shows that reaching the tagged sum (0,4) in G⊕C₈ suffices: its length is 4, 12 or 20, and each forces a 12-sum among the 23 terms.",
  "hypothesis": {
    "idea": "Every 23-element subset of G/2G=F₂⁵ contains an 18-element core whose tagged subset sums cover G⊕C₈ for every choice of lifts.",
    "why": "Write a projected site as (a,b), with a the three C₄ parity bits and b the two C₂ bits. In the binary group algebra of G⊕C₈, the linear part of 1+e_(g,1) is t+a·x+b·y, with t⁸=xᵢ⁴=yⱼ²=0. The maximum degree is 18. Thus if the product of 18 such linear forms has coefficient 1 at t⁷x₁³x₂³x₃³y₁y₂, the product of the actual 18 factors equals that monomial, which is the sum of all group elements. Every tagged target then has an odd indexed count, independently of the lift.",
    "compute": "Enumerate the 23-of-32 site sets up to translations and automorphisms induced by G. For each representative, test its 18-subsets by truncated binary polynomial multiplication, stopping at the first coefficient 1. A successful core also eliminates every multiplicity pattern containing it. For any core-free representative, search its three high bits per term for an avoiding lift; report a counterexample only if exact indexed subset-sum DP on the resulting 23 explicit terms gives N₁₂=0."
  }
}
