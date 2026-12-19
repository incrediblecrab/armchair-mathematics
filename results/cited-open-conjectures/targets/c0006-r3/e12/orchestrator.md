{
  "action": "deepen",
  "reason": "For odd q, a C₅ word can reach B−1 but not B. Adding one vertex while allowing edges inside its red neighbourhood to change tests a larger family than either the two-exception repairs or the mod-8 search. For a fixed core order and insertion gap, it needs only one Boolean variable per core vertex.",
  "hypothesis": {
    "idea": "Set k=3, q=2t+1 and B=5t+3. Use the logged C₅ blue pairs AB, AC, BE, CD, DE. Start with the B−1 word (AB)^t A E^(t+1) (DC)^t. Insert z in any gap, choose any subset S of old vertices, make z red exactly to S, and turn every old red edge inside S blue.",
    "why": "The seed has blue maximum q: its left cap attains q. A path crossing both caps must alternate A and C until it finishes in one cap; neither letter sees E, and the s-th crossing letter on either side has depth at least 2s−1. With only one cap, crossings to E use B or D and obey the same depth bound. The repair preserves red-triangle-freeness because S becomes a blue clique. It also retains every possible old red edge consistent with that choice of S.",
    "compute": "Test every gap for 2≤t≤32 by lazy SAT on membership in S. For each forbidden blue AP found by the exact left-start DP, add one clause: at least one path neighbour of z must enter S, or at least one endpoint of an originally red core edge on the path must leave S. If the seed orders fail, vary the core order before abandoning the family: the five blue pair-clique sizes sum to 2(B−1)=5q−1, so exactly one has size q−1 and the other four have size q. This fixes the letter counts up to symmetry. For a hit, output the word, gap, S and exact DP maximum on all B vertices."
  }
}
