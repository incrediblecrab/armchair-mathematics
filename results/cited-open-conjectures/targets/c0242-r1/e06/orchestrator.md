{
  "action": "deepen",
  "reason": "The periodic searches fixed a core or varied its tails. Two interior intervals can change the phase independently at four arbitrary boundaries. A pair-sum search tests every placement in quadratic time per row and template choice.",
  "hypothesis": {
    "idea": "On the folded grid t=min(k,n−k), use a periodic word P except on two disjoint intervals, where independently shifted words Q and R replace it. Test mirrored profiles and, for odd n, also profiles with F(n−k)=1−F(k).",
    "why": "For mirrored profiles only moments with j≡n mod 2 survive; for complement-reflected odd rows only M₀ and M₂ survive. In either case, replacing a word on an interval adds a two-coordinate moment vector obtainable by prefix subtraction. Thus both interval locations can be free without requiring a four-boundary enumeration.",
    "compute": "Start at n=8240,8241,8246–8251 with P repeating 001, 0011, or 000111 and Q,R independently chosen rotations of P. Let T be the baseline moment pair and D_Q(t), D_R(t) the prefix changes on folded weights below t. Sweep the start c of the second interval, storing D_Q(b)−D_Q(a) for a<b≤c. For each d>c look up −T−D_R(d)+D_R(c). Use modular keys but retain all matching placements. For each nonconstant hit, reconstruct the full profile and evaluate M₀ through M₃ over the integers; report its word, phases, interval endpoints, reflection rule, and first nonzero moment to certify the exact deficit."
  }
}
