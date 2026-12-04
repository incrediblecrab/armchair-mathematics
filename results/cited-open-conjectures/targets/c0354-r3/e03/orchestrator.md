{
  "action": "extremes",
  "reason": "Search by small slack H=n−p−q rather than small n. At fixed H, shifting reduces the unrestricted problem to one finite compatibility graph whose weights vary with p and q. This can test arbitrarily large parameters without assuming the extremizer resembles a product.",
  "hypothesis": {
    "idea": "A nonproduct family may win near a tie between adjacent product splits. For H=2r, allocating 2i slack coordinates to the intersection block gives leading size p^i q^(r−i)/(i!(r−i)!) as p,q grow proportionally. Adjacent leading terms tie at p/q=(i+1)/(r−i); test on and just off these rays.",
    "why": "Left-shift an extremizer. For members A,B of ranks k,l, put t=max(p,k+l−n+q). The minimum intersection over their left-shift closures is max_j(|A∩[j]|+|B∩[j]|−j), by prefix matching. A prefix witnessing at least t must have t≤j≤k+l−t, hence p≤j≤p+H. Thus only the number h of holes in the first p positions, the exact middle H-bit mask M, and the number b of ones in the last q positions matter. Every occupied profile can be filled completely without losing compatibility.",
    "compute": "Build the graph first for H=4,6,8, then odd slacks and larger H as feasible. Profile (h,M,b) has weight binom(p,h)binom(q,b). For two profiles let D=max_{0≤s≤H}(|M∩[s]|+|M′∩[s]|−s). They are compatible exactly for the shifted-closure test when D≥max(h+h′,|M|+|M′|+b+b′−H); apply this also to self-pairs. Search for a clique of weight at least P+1 using the exact product benchmark, reusing the graph across parameters. For any hit, output the profiles and independently certify their total weight and minimum common ones and zeros over every profile pair."
  }
}
