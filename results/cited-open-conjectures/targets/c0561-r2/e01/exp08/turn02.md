REPORT:

**The conditional-marker construction cannot yield a counterexample, for any number of triples or any tail length.** Exact weighted-Dilworth optimization gave strict deficits in all 538 short-tail cases with \(d\ge4\) and \(2d+2\le 3t+s\le30\). The closest ratio was \(24{,}633/27{,}405\), at \((t,s,d)=(8,6,4)\). With no tail and \(d=4\), the ratio rose from \(361/495\) at \(t=4\) to \(23{,}950/27{,}405\) at \(t=10\), but a slicing argument rules out crossing the bound.

The key exact computation is that the eight triple words, in bitmask order with the marker as the high bit, have charges \(0,1,1,3,1,2,2,2\). Thus exactly \(\binom{3}{c}\) words have charge \(c\). Fixing a word of charge \(c\) in one triple leaves a Sperner family on \(n-3\) points in the same construction, with budget \(d-c\). This holds for **every** antichain in the ball, not just unions of profiles.

To close the induction, prove the bound for \(n\ge2d-1\). At \(n=2d-1,2d,2d+1\), \(\binom nd\) is a middle-layer size, so Sperner’s theorem suffices. Budget zero admits only the empty set; negative budgets admit nothing. Otherwise \(n\ge2d+2\). Remove a triple (\(k=3\)), or one ordinary point if no triples remain (\(k=1\)). Since \(n-k\ge2d-1\ge2(d-c)-1\), induction applies to each nonempty slice. Summing gives
\[
|\mathcal F|\le\sum_{c=0}^{k}\binom{k}{c}\binom{n-k}{d-c}=\binom nd.
\]
So the hypothesis is ruled out, including the unsearched short tails. This does not decide the conjecture for families outside this construction.
