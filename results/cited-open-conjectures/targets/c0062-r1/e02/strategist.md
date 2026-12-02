[
  {
    "idea": "Test two box transfers that cross the same row boundaries: λ=(4m,3m,2m,m), μ=(4m−1,3m−1,2m,m+1,1), for m=2,3,4 and k=2,3,5.",
    "why": "The partial-sum differences are (1,2,2,1). No internal boundary separates the transfers, so different paths through intermediate partitions can cancel. Yet the dominance interval contains at most 2·3·3·2=36 partitions, even at size 40.",
    "compute": "In five variables, compute the monomial coefficients of monic P_λ(t^k,t) on [μ,λ] by triangular substitution in the first Macdonald difference operator, whose eigenvalue at ν is Σ_i t^(kν_i+5−i). Lower terms cannot contribute to μ. Multiply by F_λ=∏_{x∈λ}[k arm(x)+leg(x)+1]_t and extract [z^μ]Δ_t[Z₅] by (4.2). Scan all coefficients of each resulting polynomial.",
    "progress_signal": "A negative integer at degree d gives a candidate (λ,μ,k,d); verify that integer by Macdonald branching in five variables instead of the eigenvector recurrence. A clean run excludes all degrees for nine mixed-shape cases."
  },
  {
    "idea": "Test rectangular sources through the dual arrow: λ=(4^s), μ′=(2s,s+1,s−1), for s=4,5,6 and k=2,3.",
    "why": "The target has three columns and 2s rows, but on the dual side λ′=(s,s,s,s) is just a determinant power in four variables. Its coefficient can be isolated without solving a transition matrix or treating the inverse primal matrix as the dual.",
    "compute": "Ordinary Hall duality followed by ω and Macdonald parameter interchange gives W_{μ′}(t)=Σ_α A(α,μ;k)P_{α′}(t,t^k)/F_α, with F_α=∏_{x∈α}[k arm(x)+leg(x)+1]_t. Set D=∏_{i≠j}(x_i/x_j;t)_k in four variables. Finite Macdonald orthogonality gives A(λ,μ;k)=F_λ·CT[W_{μ′}(t)(x₁x₂x₃x₄)^(−s)D]/CT[D]. Compute W by q-Whittaker branching; only its monomials with every exponent within 3k of s can contribute.",
    "progress_signal": "Perform the constant-term division exactly and inspect the normalized quotient, not the signed kernel. Independently check any negative degree by triangular expansion of W_{μ′} in the four-variable P(t,t^k) basis and multiplication by F_λ."
  },
  {
    "idea": "Look for a negative coefficient a fixed distance below the highest degree, uniformly in k. Test λ=(3m+1,2m+1,m,1), μ=(2m,m+1,m+1,m+1,m), for m=3,4,5 and offsets j=1,…,16.",
    "why": "These targets are far below their sources. At the upper edge, simultaneous parameter inversion fixes monic Macdonald P, and P_λ(t^k,t) agrees with P_λ(t) modulo t^k. This turns the search into one Hall–Littlewood calculation per pair, with no large-k scan.",
    "compute": "Put H=n(μ)−n(λ), E=k n(λ′)+n(μ), and R=t^H b_{λ,μ}(t^(−1),t)·∏_i(t;t)_{m_i(λ)}/(1−t)^|λ|. Then [t^(E−j)]A(λ,μ;k)=[t^j]R for j<k: the product quotient is F_λ modulo t^k, and deg K_{ν,μ}=n(μ)−n(ν) ensures reversal loses no precision. Compute b by (1.6), K(t)^(−1)K(t^(−1)); only intermediate ν with n(ν)−n(λ)≤16 enter.",
    "progress_signal": "If [t^j]R is negative, take k=max(11,j+1), set d=E−j, and independently recompute [t^d]A by (4.2). Nonnegative results instead exclude each tested offset for every k>j, strengthening the evidence for positivity without settling the conjecture."
  }
]
