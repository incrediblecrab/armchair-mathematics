REPORT:
None of the 32 seeded completions was fully saturated. Every resulting \(G\) had \(\delta(G)=14\) and was 6-extendable, but each had **at least 148 dispensable edges**. The exact histogram of uncapped addable pairs in \(H\) (count: number of runs) was `148: 4, 149: 5, 150: 4, 151: 9, 152: 8, 153: 2`.

Seed 8 tied for the fewest addable pairs. Direct perfect-matching counts on all \(\binom{22}{10}=646{,}646\) residual 10-sets ranged from 1 to 366, with exactly one set attaining 1. After deleting \(G\)-edge \(\{0,6\}\), the minimum was still 1: every 6-matching in \(G-\{0,6\}\) therefore still extended. Checking all 155 edges of \(G\) directly confirmed **7 critical and 148 dispensable**.

The two seeded barriers protected their designated edges, but the degree cap stopped every run far short of saturation. This greedy strategy looks unpromising; it yielded no counterexample and does not exclude other completions of the same seed.
