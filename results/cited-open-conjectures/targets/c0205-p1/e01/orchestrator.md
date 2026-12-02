{
  "action": "team",
  "reason": "Start with k=3, the first open case. Degree counts alone cannot certify a counterexample: if no vertex has both degrees 3, some arc must have a tail of outdegree greater than 3 and a head of indegree greater than 3. Its necessity requires a separating cut.",
  "hypothesis": {
    "idea": "Test three routes in parallel: exact search at k=3 starting with n=6 and increasing n; dense examples with n=k+3 as k varies; and cyclic families of blocks joined across separators of size k−1.",
    "why": "Exact search makes no structural assumptions. The dense regime has a useful simplification: deleting k−1 vertices leaves four, so every cut not explained by a degree bound splits the survivors 2 against 2. The block construction tests whether such essential cuts are easier to arrange in larger, sparser examples.",
    "compute": "Use ordered partitions (L,S,R) with L,R nonempty and |S|=k−1. Require at least one arc from L to R for every partition, and require each present arc to be the unique L-to-R arc for some partition. Also require max(d⁺(v),d⁻(v))>k at every vertex. For any hit, return the arc list, degree pairs, and one witness partition per arc; independently check strong connectivity after every deletion of at most k−1 vertices."
  }
}
