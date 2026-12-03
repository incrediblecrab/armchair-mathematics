[
  {
    "idea": "Move one box across a sequence of equal-row pairs. Take μ=(2s−1,2s−1,2s−3,2s−3,…,1,1) and λ=μ+ε₁−ε₂ₛ. Start with s=3,4,5 and k=2,5,11.",
    "why": "Every proper prefix of λ exceeds the corresponding prefix of μ by exactly one. This makes the signs in (4.2) explicit: each separate run of cuts crossed by a monomial contributes one factor t−1. The equal rows forbid some tableau chains, so one can test whether the surviving chains compensate those signs.",
    "compute": "In the Macdonald horizontal-strip branching rule, let β be the shape after i letters and pᵢ=|β|−(μ₁+⋯+μᵢ). Only pᵢ=0,1 can contribute; take p₀=p₂ₛ=0. For i<2s, β is the first i rows of λ with at most one box missing. Multiply each branching weight by t−1 when a run of ones starts, by t when it continues, and by 1 otherwise. These are the exact Δ_t weights: a run of length L can be split into j consecutive roots in binom(L−1,j−1) ways, giving (t−1)t^(L−1) after summation. Sum by shape, multiply by F_λ, and scan the full polynomial.",
    "progress_signal": "The first test is (6,5,3,3,1)→(5,5,3,3,1,1), of size 18. Verify any negative degree independently by vertical-strip Pieri; a negative contribution from a single run does not count."
  },
  {
    "idea": "Test long hooks against an all-twos target: λ=(3s,1^s), μ=(2^(2s)), for s=4,5,6,8 and k=2,3,7.",
    "why": "Removing a vertical j-strip from μ has exactly one outcome, whereas multiplying a Macdonald row by e_j produces two hooks. Solving for the desired hook therefore requires repeated subtraction, with no sum over different Hall–Littlewood predecessors to compensate at that step.",
    "compute": "Put q=t^k and C_j=[P_μ(t)]P_(4s−j,1^j)(q,t). For 1≤j≤s set a=4s−j and ν_j=(2^(2s−j),1^j). Vertical Pieri gives C_(j−1)+p_j C_j={2s choose j}_t [P_(ν_j)(t)]P_(a)(q,t), where p_j=(1−q^(a−1)t^(j+1))(1−q^a)/((1−q^(a−1)t)(1−q^a t^j)). For the row data, including C₀, use [P_ν(t)]J_(a)=(q;q)_a Q_ν(t)[1/(1−q)] by Cauchy, then divide by the row integral factor. The principal specialization is cheap by one-variable branching: every subshape has width at most two and every removed horizontal strip has size at most two.",
    "progress_signal": "Scan F_λ C_s after exact cancellation, not C_s or an alternating summand. A negative integer coefficient gives a specific (s,k,d) to check by (2.11); otherwise the full degree scans rule out those hooks at the tested slopes."
  },
  {
    "idea": "Search for a negative interval at degrees proportional to very large k, rather than a negative at a particular layer boundary. Fix μ=(4,3,3,2,2,1,1) and try λ=(7,5,4),(7,6,3),(8,5,3).",
    "why": "At t=1 the Hall–Littlewood basis is monomial. These targets admit competing groupings into the source parts: for (7,5,4), for example, both (4+3,3+2,2+1+1) and (3+2+2,4+1,3+1) work. The leading term at t=1 provides an exact test of the combined layers throughout an interval of d/k, without guessing how large k must be.",
    "compute": "Compute the three size-16 numerators B(q,t) by Pieri. Let v be the order of B at t=1 over Q(q), m=16−v, and G(q)=(B/(1−t)^v)|_(t=1). For m>0 and nonintegral rational x, along multiples k of its denominator the leading k^(m−1) coefficient of [t^(kx)]A is H(x)/(m−1)!, where H(x)=Σ_(i<x) [q^i]G(q)·(x−i)^(m−1). This follows by extracting the leading pole of each activated layer. Use exact real-root isolation to test the sign of H between consecutive integer knots.",
    "progress_signal": "If H is negative anywhere, choose a rational x there and double denominator-multiples k until exact extraction gives a negative integer at d=kx; verify it by (4.2). If H is nonnegative on every interval, that rules out this leading-order obstruction for the three pairs, not a smaller-order negative coefficient."
  }
]
