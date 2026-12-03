{
  "action": "extremes",
  "reason": "Test small slack s=n−p−q with large p,q. In this regime the unrestricted shifted search reduces to a graph that depends only on s. One graph can therefore test many previously unreachable triples, especially where two product splits nearly tie.",
  "hypothesis": {
    "idea": "Near a tie between product splits, a nonproduct family may win on lower-order terms. Search all shifted families there, rather than only splices of the tied products.",
    "why": "In the shifted-ideal test, a prefix cut d must witness both bounds. A cut d<p cannot certify p common ones, and d>n−q leaves too short a suffix to certify q common zeros. Thus only d=p+h, 0≤h≤s, matters. Record each set by (a,T,b): a missing elements in the first p positions, its trace T on the middle s positions, and b elements in the last q positions. Compatibility depends only on these types, so taking a whole compatible type loses nothing. Its exact weight is binom(p,a)binom(q,b).",
    "compute": "Write [0]=∅. Types (a,T,b) and (a',U,b') are compatible iff some h satisfies both a+a'+|[h]∖T|+|[h]∖U|≤h and b+b'+|T∖[h]|+|U∖[h]|≤s−h. Apply the self-test first; it implies a+b≤floor(s/2). Build the graph once for each s=6,7,8, then search for a clique of weight at least M+1 using the exact global product benchmark. With r=floor(s/2), prioritize integer p,q near p/q=(x+1)/(r−x), 0≤x<r, where adjacent full-budget splits tie to leading order. For any gain, return the type list, a witnessing h for every pair including self-pairs, the exact weight sum, and M."
  }
}
