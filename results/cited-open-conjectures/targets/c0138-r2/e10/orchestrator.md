{
  "action": "deepen",
  "reason": "The strongest reported quartic near miss, 3⁴−5·2⁴=1, still has unchecked convergents above the height cutoff. A sharper Padé remainder gives a concrete route to testing every denominator for k=5, and the same certificate applies to infinitely many other radicands.",
  "hypothesis": {
    "idea": "Use the quartic seed r/2 for every odd r≥3 with k=(r⁴−1)/16. Test whether any later convergent beats the seed and exceeds 3/2; aim for an all-denominator decision for the family.",
    "why": "For k=5, the proposed Padé growth and decay bases are A=2624 and E=40. The exact inequality A⁶<E¹³ is decisive: it gives an exponent 13/6 strictly below the 7/3 required of |q·k^(1/4)−p| by a witness. Thus a finite convergent check can settle this radicand without assuming a height cap.",
    "compute": "Put B=r⁴ and z=1/B. Use the epoch-8 Padé pair with exponent 1/4. Verify the remainder bound |Q_n(1−z)^(1/4)−H_n|≤z^(2n+1)/(4·4ⁿ(1−z)^(n+1)) from its hypergeometric tail and |binom(n−1/4,2n+1)|≤1/(4·4ⁿ). After clearing denominators, verify |v_n|≤2Aⁿ and |v_n·k^(1/4)−u_n|≤LE^(−n), with A=32(B+1), E=(B−1)/2 and L=r/[4(B−1)], and check adjacent determinants are nonzero. For r=3, the determinant argument should force either 2qL≤1 or q^(1/6)<A²(2L)^(13/6)/5. Enumerate convergents through that exact cutoff and test M²>P³. For larger r, use A³≤E⁷: once A²(2L)^(7/3)≤k, the q-dependence cancels and rules out the entire 2qL>1 branch. Prove an explicit threshold in r, handle the seed and 2qL≤1 branch separately, and check the finitely many remaining r exactly."
  }
}
