[
  {
    "idea": "Test the first overlap of two q-layers for λ=(m,m,b), μ=(m−1,m−2,b,2,1), with m=7,8,9 and b∈{2,m−2}.",
    "why": "The three cells removed from λ and the three added to μ each form an L. The first possible q-layer is 3; layer 4 is the first that can cancel it. Choosing b=2 or b=m−2 puts a repeated target part next to opposite ends of the transfer.",
    "compute": "Write f_j(t)=[q^j]F(q,t)/(1−t)^n. Compute only through q^4 and t^61 by Macdonald orthogonality in the Hall–Littlewood basis, using G_{αβ}=⟨P_α[X],P_β[(1−q)X]⟩_t. Skew branching gives ord_q G_{αβ}≥|α∖β|: a degree-j term requires a common subshape of size n−j. The same bound survives triangular solution by the triangle inequality, so f_0=f_1=f_2=0. For k=11,19,31 and 0≤h<k, evaluate exactly A(k,4k+h)=[t^(k+h)]f_3+[t^h]f_4.",
    "progress_signal": "A negative sum gives the explicit degree d=4k+h; reproduce it by horizontal-strip branching and Hall–Littlewood inversion. A negative coefficient of f_4 alone does not count."
  },
  {
    "idea": "Test staircase sources λ=(r,r−1,…,1) against long hook targets μ=(a,1^(n−a)), where n=r(r+1)/2, a=r−3 and 6≤r≤9.",
    "why": "This hook target extracts an alternating sum of exactly four horizontal-strip sizes. The row-source theorem does not control their cancellation, yet the staircase makes the sum small enough to compute every degree rather than sample an edge.",
    "compute": "Let c_τ=∏_{x∈τ}(1−q^arm(x)t^(leg(x)+1)). From the adjoint of the vertex operator in (4.2), the column formula (5.2), and principal specialization (§2.6), C_k equals (t;t)_(n−a)/(1−t)^n times Σ_η (−1)^(s−a) q^n(η′) ψ_{λ/η}(q,t)c_λ/c_η, evaluated at q=t^k. Here η interlaces λ, s=n−|η|≥a, and ψ is the monic Macdonald one-variable branching weight. There are only Σ_{j=0}^3 binom(r,j) terms. Sum exactly, cancel denominators, and scan the full polynomial for k=2,3,7,13.",
    "progress_signal": "Record the first negative degree and the four signed strip-size contributions there; verify their sum independently by triangular inversion. If none is negative, the full supports of these 16 specializations have been checked."
  },
  {
    "idea": "Compare equal-area complements in a 5-by-2m rectangle: λ=(2m,2m−1,m−2,3), μ=(2m−1,2m−2,m−2,4,1), and their complements, for 6≤m≤9.",
    "why": "The two pairs have exactly the same monic transition coefficient B but different integral hook multipliers H_τ=∏_{x∈τ}[k arm(x)+leg(x)+1]_t. The multipliers have equal degree because the sources occupy half the rectangle. For k≥4 they are distinct: λ has four arm-one cells and λᶜ has three, and different arm lengths give disjoint exponent ranges. Thus neither multiplier divides the other; positivity on one side need not transfer to the other.",
    "compute": "Pad to five parts and set τᶜ_i=2m−τ_(6−i). In five variables, inversion of the variables followed by multiplication by (x₁⋯x₅)^(2m) complements both monic Macdonald and Hall–Littlewood P functions, proving B_{λμ}=B_{λᶜμᶜ}. Compute B once per k=4,7,11 by branching and monomial inversion. The prefix deficits are (1,2,2,1), so the dominance interval has at most 36 partitions. Scan both H_λ B and H_{λᶜ} B after exact cancellation.",
    "progress_signal": "A negative coefficient in either normalized polynomial identifies which pair to recompute directly, without complement symmetry. A signed factor in the hook ratio is not a counterexample."
  }
]
