{
  "action": "extremes",
  "reason": "The height search at N=57 cannot rule out a large-height winner. Root spacing gives a different test: across all lengths, it reduces an entire regime to finitely many moduli and hit counts, without a height assumption.",
  "hypothesis": {
    "idea": "Any primitive winner with m hits must have m ≤ R(q/gcd(q,24)), where R(d) is the number of roots of 1 modulo d and R(1)=1. Test the complementary regime exhaustively.",
    "why": "Take q>0, gcd(a,q)=1, d=q/gcd(q,24), and positive endpoint roots x<y. All hit roots occupy at most R(d) classes modulo d. If m>R(d), set h=floor((m−1)/R(d)); then y−x≥hd and m≤2hR(d). A strict win requires (y−x)²≤y²−x²<q(b_m²−1)/24<9dm². Hence d<36R(d)². This leaves finitely many d: each prime power p^e with p≥5 contributes p^e/4 to d/R(d)², and the factors at 2 and 3 are bounded below.",
    "compute": "Enumerate those d by prime powers, then q=cd with c dividing 24 and gcd(q,24)=c. Skip q=24, whose only unit square class is the benchmark. For S=R(q), the full-period bound y−x≥q(m/S−1) forces m<S/(1−3S/√(24q)); the denominator is positive for q≠24 by the prime-power formula for S. Use exact integer comparisons. For each remaining m≥13 and unit square class, score consecutive m-root blocks starting in the first positive period: shifting forward by q only increases y²−x². Return (N,q,a)=(1+(y²−x²)/q,q,x²) and both exact counts for any strict win; otherwise record the verified necessary condition, not a proof of the conjecture."
  }
}
