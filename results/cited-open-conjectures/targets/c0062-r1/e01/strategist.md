[
  {
    "idea": "Look for a negative coefficient at large k in the small pairs (λ,μ)=((4,3,1),(3,2,2,1)) and ((5,3,1),(3,3,2,1)).",
    "why": "The paper checked these sizes only through k=10. Substituting q=t^k moves the term q^i t^j to degree ki+j. At large k, different q-degrees stop overlapping in the numerator, so a cancellation present throughout the checked range need not persist after normalization.",
    "compute": "Compute N(q,t)=⟨J_λ(q,t),Q′_μ(t)⟩=Σ c_ij q^i t^j by the four-variable extraction [z^μ]Δ_t J_λ(q,t)[Z] from (4.2). Set n=|λ| and L=max(11,1+deg_t N). For k=11,L,2L,4L, divide N(t^k,t) by (1−t)^n exactly and scan the coefficients.",
    "progress_signal": "Certify any negative degree d by the integer sum Σ_{ki+j≤d} c_ij binom(n−1+d−ki−j,n−1). A negative c_ij alone does not count: the denominator still mixes degrees even when k≥L."
  },
  {
    "idea": "Test a single-row source against four-row staircase targets μ=(m+6,m+4,m+2,m), m=1,2,3, at k=2,3,4.",
    "why": "These targets have sizes 16, 20, and 24. Removing the last box of each row gives a horizontal strip with four separated columns. Its Hall–Littlewood branching weight still has signed coefficients after one factor of 1−t is canceled. The paper’s single-row product (5.1) concerns a different source, not J_(n).",
    "compute": "Put q=t^k. By the one-row Macdonald Cauchy identity and (2.13), the desired coefficient is S_μ=(q;q)_n Q_μ[1/(1−q);t]/(1−t)^n. Compute it over Z[t] with S_empty=1. For each nonempty ρ, sum q^|ν| S_ν · φ/(1−t) · Π_{j=|ν|+1}^{|ρ|−1}[kj]_t over proper interlacing ν. Here δ_j=ρ′_j−ν′_j and φ=Π_{j:δ_j=1,δ_{j+1}=0}(1−t^{m_j(ρ)}). This recurrence splits the alphabet 1/(1−q) into 1+q/(1−q); cache each subpartition once.",
    "progress_signal": "A negative [t^d]S_ρ after summing all strips certifies the explicit pair ((|ρ|),ρ), even if ρ is only an intermediate subpartition. If none occurs, the run certifies positivity for every visited target at that k."
  },
  {
    "idea": "Search two-column targets μ_i=(2^i,1^(n−2i)), i=2,3,4, for many-corner sources λ=(6,4,3,2,1) and (8,6,4,2,1) at k=2,3.",
    "why": "The pure-column coefficient is exactly t^{k n(λ′)}(t;t)_n/(1−t)^n, hence positive. Moving a few boxes into the second column introduces subtractions in the Hall–Littlewood Pieri inversion. These can be tested without building the degree-21 transition matrix.",
    "compute": "Write A_i for the normalized coefficient, q=t^k, Y(z)=(1+z)/(1−q), and G(z)=J_{λ′}(t,q)[Y(z)]. Compute G only through z^4: use Y(z)=Y(qz)+z and one-variable Macdonald branching, starting with J_ρ(t,q)[Y(0)]=q^{n(ρ)} from §2.6. Only removals totaling at most four boxes contribute. For d=0,…,4 solve [z^d]G=(1−t)^n Σ_{i=0}^d A_i/((t;t)_i (t;t)_{d−i} (t;t)_{n−d−i}). This triangular identity follows by pairing with Q′_(1^d)Q′_(1^(n−d)) and applying (5.2), (6.6), and Macdonald duality.",
    "progress_signal": "Require the d=0 equation to reproduce the pure-column product as a normalization check. A negative integer [t^e]A_i in the solved coefficient, with λ,i,k,e recorded, is a certificate for Conjecture 1.5 itself, not just for an inferred dual statement."
  }
]
