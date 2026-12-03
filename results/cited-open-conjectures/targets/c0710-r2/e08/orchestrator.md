{
  "action": "deepen",
  "reason": "Folding root labels by sign improves the seven-prime cap from H³ to 2H. It also bounds the seed multiplier by ⌊2H/w₁⌋, giving a finite search at N=57 and N=70 without an arbitrary step cutoff.",
  "hypothesis": {
    "idea": "Test whether any primitive step with exactly seven prime factors gives 13 squares in span H=56 or 14 in span H=69.",
    "why": "Negate each root's label word if needed to fix its heaviest bit. Among 13 resulting six-bit suffixes, two have distance at most two: disjoint radius-one balls would require 13·7>64 words. Thus for two original roots, either their difference or their sum z is a positive multiple of bB, where B is the product of the heaviest weight and four other agreeing weights. Let D be the product of the heaviest weight and the two omitted weights. Some two original roots agree on these three labels since 13>8, so the root-window width L is at least bD. If u,v are the extreme roots, then Lz≤2vL≤2(v²−u²)≤2Hq. Writing z=mbB and using BD=w₁P and q≤b²P gives mw₁≤2H.",
    "compute": "For each H, enumerate seven-factor steps with w₁≤2H, retaining the earlier necessary product inequalities. Try all 15 choices of B and 1≤m≤⌊2Hq/(b²BD)⌋. For z=mbB, enumerate index gaps g≤H divisible by z/gcd(z,q). The candidate roots are |z−gq/z|/2 and (z+gq/z)/2, covering both the sum and difference cases. Keep integral primitive pairs and count exact squares in every containing window. Report an explicit winning progression and its indices, or an exhaustive seven-prime exclusion at each target."
  }
}
