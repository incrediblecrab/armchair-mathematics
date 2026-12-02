REPORT:
**No order-25 counterexample exists.** The stable principal specialization distinguished all 104,636,890 unlabeled trees on 25 vertices. Each was counted once: its unique centroid determines an unordered multiset of rooted limbs of total order 24, each of order at most 12.

Writing \(S_T=\operatorname{ps}(X_T)\), I evaluated the rooted coloring recurrence modulo \(p=998244353\). The common denominator \(D_{25}\) was nonzero at both points: \(D_{25}(3)\equiv838432950\) and \(D_{25}(9)\equiv663669727\pmod p\). At \(q=3\), the numbers of buckets of sizes 1 through 6 were respectively **94,224,030; 4,938,618; 172,325; 4,548; 89; 2**, leaving **5,483,801** tied unordered pairs.

Over precisely those pairs, the exact certificate was
\[
\prod_{\substack{\{T,T'\}\\ S_T(3)\equiv S_{T'}(3)\bmod p}}
\bigl(S_T(9)-S_{T'}(9)\bigr)^2
\equiv 394988182\not\equiv0\pmod p.
\]
Thus \(q=9\) separated every first-point tie. Equal stable specializations would agree at both points, so no pair remained for coefficient comparison. Combined with the reported checks through order 24, this raises the minimum possible counterexample order to **26**; Conjecture 2.11 remains open.
