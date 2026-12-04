REPORT:

**Neither prescribed-degree family can produce a counterexample, for any prime power \(q\).** At \(q=9\), all 291,730 labelled \(K_5\) capacity vectors admit a 36-term zero sum. Every one of the 28,254,423,215 labelled \(K_6\) side vectors admits both a 45-term and a 54-term selection with all degrees divisible by 9. Thus *any* two sides give a 99-term zero sum without using the bridge.

**\(K_5\), all \(q\).** Write \(d_e=q-1-m_e\), so the total deficit is \(D=2q-6\). If a \(K_4\) fails the opposite-edge test, choosing the larger deficit from each of its three opposite pairs gives a triple of edges with deficit sum strictly greater than \(D/2\). I enumerated all \(8^5=32{,}768\) ways to choose such triples across the five \(K_4\)'s. In 32,748 choices, two triples are disjoint; their sums cannot both exceed \(D/2\). In the remaining 20, four triples cover each edge at most twice; their sums cannot total more than \(2D\). So some \(K_4\) always passes. On it, take equal counts on opposite edges, choosing the three counts to sum to \(2q\). This selects exactly \(4q\) edges and gives each of the four vertices degree \(2q\).

**Bridged \(K_6\)'s, all \(q\).** With the bridge unused, I tested for internal degrees \(qh_i\) at both heights \(H=\sum_i h_i=10,12\), using the integral Tutte \(f\)-factor inequalities. Both heights were attainable on **every** side for \(q=3,4,5,7,8,9\); at \(q=2\) no side has the required capacity. Taking height 10 on one side and 12 on the other selects \(5q+6q=11q\) edges with every degree divisible by \(q\).

For \(q\ge11\), the finite certificate used \(a_e=\lfloor6m_e/q\rfloor\). Then \(0\le a_e\le5\) and \(\sum a_e\ge51-21/q>49\), so the entries can be reduced to total 50. The exact search covered all **4,855,600,971** labelled vectors at that total, with no exceptions. For each height it certified an \(h\), zero on isolated vertices, such that for every disjoint \(A,B\),
\[
6\bigl(h(A)-h(B)\bigr)+\sum_{v\in B}d_{G(a)-A}(v)\ \ge\ \max(0,c-1),
\]
where \(c\) counts components remaining after deleting \(A,B\) and globally isolated vertices. Using capacities \(\lceil qa_e/6\rceil\le m_e\) preserves the support and gives a left side at exponent \(q\) at least \(q/6\) times as large. The Tutte odd-component count is at most \(c\) and has the same parity as that left side, so the exact \(f\)-factor inequalities hold.

These are certificates of **existence** of the required subsequences throughout the proposed families. They rule out this counterexample strategy, not counterexamples to Conjecture 1.1 elsewhere.
