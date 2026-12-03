{
  "action": "deepen",
  "reason": "At q=9, k=r=5, every unresolved eleven-point sequence has one point of multiplicity m between 9 and 17. Translating it to zero preserves all 45-term zero sums and lets its copies supply any length from 0 to m, not just 0 or 9. This gives a stronger test on the existing eleven-point kernel classes.",
  "hypothesis": {
    "idea": "Distinguish the repeated point h and delete its coordinate from the tagged kernel. A zero sum on the other ten translated points of any length L in [45-m,45] completes immediately. Also test L in [22-m,m+1]: this shorter interval suffices too.",
    "why": "For the shorter interval, the L-term block and the m zeros together realize every zero-sum length from 0 through s=m+L, since L≤m+1. Now s≥22. While s<45, at least 85-s≥41 terms remain. Since D(C_9^5)=41, they contain a zero sum of length j≤41. If j+s≥45, pad it to 45; otherwise j≤44-s≤s+1, so adjoining it extends the interval without a gap. This must reach 45.",
    "compute": "For each of the 74,855 reduced kernel classes, test anchor and cap choices up to permutation symmetry. Puncture at h and screen ternary kernel vectors z with 3z_i≤c_i, testing L=3Σz_i against both intervals without requiring 9 to divide L. On misses, apply the same tests to mod-9 lift directions and enforce compatibility across directions. For any surviving actual lift, let A have columns g_i-g_h for i≠h. Compute the exact indexed count Σ_{0≤x≤c, Ax=0 mod 9} binom(m,45-Σx_i)∏binom(c_i,x_i), taking out-of-range binomials as zero. Only a zero count with explicit columns and multiplicities is a counterexample."
  }
}
