{
  "faithful": false,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1, Introduction: “Let k, ℓ ⩾ 2 and let b_{k,ℓ}(n) denote the number of partitions of n into powers of ℓ with each power appearing at most k times.” §3, Further remarks (unnumbered question): “As a generalisation, we ask whether it is always the case that lim sup_{n→∞} (log b_{k,ℓ}(n))/(log n) < lim sup_{n→∞} (log b_{k+1,ℓ}(n))/(log n), for all k ⩾ ℓ − 1? What about the limit inferiors?”",
  "reason": "The digits are exactly the multiplicities, but retaining §1’s standing domain means the extraction adds (k,ℓ)=(1,2); this does not affect the witness, since 4 and 5 both exceed ℓ−1=2 at ℓ=3. The quoted §3 question gives neither this witness nor an exception, and the plateau does not settle “CW2. Is k = ℓ² − 1 the first time we get linear maximum growth?” For either digit bound, write b=b_{k,3}: the units digits 0 or 3 for 3q and 1 or 4 for 3q+1 give b(3q)=b(3q+1)=b(q)+b(q−1) for q≥1. Since n₁=1 and n_{m+1}=3n_m+1, induction from b(1)=b(0)=1 gives b(n_m)=b(n_m−1)=2^{m−1}, in particular b(4)=2 and b(13)=4. For 3^{L−1}≤n<3^L there are at most two digit choices per successive residue modulo 3 and only L positions, so b(n)≤2^L; together with n_m∼3^m/2 this proves E(4,3)=E(5,3)=log₃ 2.",
  "check_next": "Check the indexing in Theorem 4: “write k + 1 = aℓ” and the printed power “n^{log_ℓ(a+1)}” would give exponent 1 at (5,3). The proof of Theorem 3 uses the factor “1 + z^ℓ + z^{2ℓ} + · · · + z^{aℓ}”, but direct multiplication gives 1+z+⋯+z⁵=(1+z+z²)(1+z³): the second factor ends at z^{(a−1)ℓ}, not z^{aℓ}."
}
