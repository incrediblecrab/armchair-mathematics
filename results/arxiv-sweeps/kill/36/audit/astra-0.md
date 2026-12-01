{
  "faithful": false,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1, Introduction: “Let k, ℓ ⩾ 2 and let b_{k,ℓ}(n) denote the number of partitions of n into powers of ℓ with each power appearing at most k times.” §3, Further remarks (unnumbered display): “As a generalisation, we ask whether it is always the case that lim sup_{n→∞} (log b_{k,ℓ}(n))/(log n) < lim sup_{n→∞} (log b_{k+1,ℓ}(n))/(log n), for all k ⩾ ℓ − 1? What about the limit inferiors?”",
  "reason": "The digits are exactly the part multiplicities, but under §1’s standing convention the extraction adds (k,ℓ)=(1,2); this is harmless because (4,3) and (5,3) satisfy both restrictions. The supplied paper records neither this equality nor an exception for it; CW2 asks instead “Is k = ℓ² − 1 the first time we get linear maximum growth?” For any L-digit ternary n, at most two digits in {0,…,5} match the required residue modulo 3 at each step, and the last digit is forced, so b_{4,3}(n) ≤ b_{5,3}(n) ≤ 2^{L−1}. For n_m=(11…1)₃, fixing c₀=c_m=0 and choosing the m−1 interior carries independently in {0,1} gives 2^{m−1} distinct expansions via d_j=1+3c_{j+1}−c_j∈{0,1,3,4}, attaining the bound even at k=4 (for n₂=4: four ones or 3+1). Since 3^{L−1} ≤ n < 3^L and log n_m=m log 3+O(1), both limsups equal log₃ 2.",
  "check_next": "Check the end index in the proof of Theorem 3’s factor “1 + z^ℓ + z^{2ℓ} + ··· + z^{aℓ}”: at (5,3) the identity is 1+z+⋯+z⁵=(1+z+z²)(1+z³), so the second factor ends at z^{(a−1)ℓ}. This off-by-one explains why Theorem 4’s “k + 1 = aℓ” and “n^{log_ℓ(a+1)}” predict the incompatible exponent 1 there."
}
