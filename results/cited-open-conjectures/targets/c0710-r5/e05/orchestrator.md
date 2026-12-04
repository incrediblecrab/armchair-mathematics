{
  "action": "deepen",
  "reason": "A strict win forces two equal short gaps between consecutive hits. This gives an all-N search above q = 10,000 without enumerating every square residue or imposing a root-height cutoff.",
  "hypothesis": {
    "idea": "Search normalized moduli 10,001 ≤ q ≤ 1,000,000 for two representations of the same qg as a difference of squares whose lower squares agree modulo q.",
    "why": "Put h = floor(m/2). If no gap g < h repeats among the m−1 consecutive hit-index gaps, their sum is at least 1+⋯+(h−1)+(m−h)h = b_m, for both parities of m. A winner has span strictly below b_m. Thus some g ≤ h−1 repeats, and the established m ≤ ρ bound makes g ≤ floor(ρ/2)−1 sufficient.",
    "compute": "For each q and eligible g, enumerate factor pairs uv=qg with u≤v of the same parity. Each gives x=(v−u)/2, y=(v+u)/2 with y²−x²=qg. Group by the unit residue x² mod q; retain a residue only if two distinct lower squares differ by at most q(b_ρ−1−g). For each retained residue, sort its roots over two periods and test every consecutive block of 5≤m≤ρ roots starting in the first period, including boundary crossings. Return the first strict win with a=x₁², N=b_m and its exact hit indices; otherwise report the contiguous modulus range completed."
  }
}
