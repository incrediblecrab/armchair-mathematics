[
  {
    "idea": "A quintic witness with 10000 < q ≤ 100000 may have a defect outside the previously searched power classes. Split by radicand first so that every signed defect can be tested.",
    "why": "For k ≥ 1000001, the necessary inequality D^15(k−1)^3k^5 < q^20 forces D ≤ 2928 throughout this band. Also p² < q³ gives p ≤ 31622776. Both bounds are uniform, so one modular computation can serve many denominators.",
    "compute": "Scan 5001 ≤ k ≤ 1000000 by exact continued fractions. For larger k, group each q by its largest exact prime-power divisor ℓ^e. Tabulate x ↦ x^5 mod ℓ once per prime and lift all unit roots for 1 ≤ |d| ≤ 2928, retaining singular branches at 5. Stop at ℓ^(5e) or when the modulus first exceeds 31622776. Enumerate bounded p in each surviving class; test q^5 | p^5−d for each block member, recover k, and check eligibility and M² > P³.",
    "progress_signal": "Record completed denominator blocks and exact divisibility hits. A null result across all blocks, combined with the logged low-k scan, excludes every quintic witness with q ≤ 100000 without a height cutoff."
  },
  {
    "idea": "A witness in degree 11 or higher may have moderate height but a radicand absent from the small-k and selected-prime searches. Search by height rather than by radicand or prime support.",
    "why": "At c ≤ H = 2^143, every such witness has q < p ≤ 8192: the necessary bound D < q^s/2 forces p > q. Thus p ≥ 3 and s ≤ 90. Fewer than 50 million (s,p,q) need inspection even before coprimality filtering.",
    "compute": "For each 11 ≤ s ≤ 90, tabulate n^s ≤ H. For each p and coprime 2 ≤ q < p, use integer division to obtain the unique nearest integer k to p^s/q^s. Require k ≥ 2, kq^s ≤ H, gcd(p,k) = 1, and k not an s-th power. Test min(p^s,kq^s)² > (|p^s−kq^s|pkq)³ directly.",
    "progress_signal": "A null result excludes all s ≥ 11 through H with unrestricted k. For a hit, report the positive integer M²−P³ and certify convergence without decimals by checking (2pq−1)^s < k(2q²)^s < (2pq+1)^s."
  },
  {
    "idea": "A witness may already be encoded by a full-rational-2-torsion elliptic curve outside the completed abc-catalog windows. Recover triples from curves rather than searching for close powers.",
    "why": "The ordered rational 2-torsion x-coordinates of a Frey curve recover its primitive triple by their gaps, up to swapping the summands. A conductor-indexed search therefore selects candidates independently of s, k, q, and defect shape.",
    "compute": "Use every full-2-torsion isomorphism class in Cremona ecdata at conductors 200000–499999, not just one curve per isogeny class. Clear denominators of the two consecutive root gaps, divide by their gcd, sort them as a < b, and set c = a+b. Deduplicate and retain triples outside the completed windows with b² > rad(abc)³. Try both assignments of b,c to A,T. For every exact A = p^s with s ≥ 4, take the largest q with q^s | T and set k = T/q^s; this minimizes P for that assignment. Check eligibility and b² > (apkq)³.",
    "progress_signal": "Report distinct triples passing the radical screen, then those with a pure-power side. Only a positive b²−(apkq)³ is a gain violation; a null result covers the inspected conductor records, not all triples of comparable height."
  }
]
