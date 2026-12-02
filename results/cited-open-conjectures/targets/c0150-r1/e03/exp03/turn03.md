REPORT:

**No counterexample among the 833 nonisomorphic complementary-routing pairs for \(d=3,\ldots,6\).** Every pair had unequal full stable principal specializations at **each** of \(q=3\) and \(q=243\) modulo \(998244353\). The proposed agreement stopped at two omitted matching edges: at both points, every pair agreed separately for zero, one, and two omissions, but differed for exactly three.

| \(d\) | Tree order | Arm-permutation orbits | Self-complementary orbits | Unordered pairs tested | Full difference product at \(q=3\) | At \(q=243\) |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 34 | 12 | 10 | 1 | 763157702 | 820194821 |
| 4 | 42 | 60 | 36 | 12 | 370352620 | 464113355 |
| 5 | 50 | 336 | 136 | 100 | 748082791 | 177151791 |
| 6 | 58 | 1968 | 528 | 720 | 89270304 | 267343719 |

The last two columns give \(\prod_{\{T,T'\}}(S_T-S_{T'})^2\bmod 998244353\), where \(S_T=\operatorname{ps}(X_T)\). All \(1-q^j\) for \(1\le j\le58\) were invertible at both points, so each nonzero product certifies inequality for **every** pair in its row. Enumeration covered all \(6^d\) labeled column choices by sorting the four routing rows. Distinct sorted rows give nonisomorphic trees: contracting the unique perfect matching recovers the spider, and an isomorphism can only permute its arms while preserving the same-endpoint versus opposite-endpoint choice at each depth.

For the omission diagnostic, each edge-subset term in inclusion–exclusion was multiplied by \(y^{|M\setminus A|}\), where \(M\) is the perfect matching and \(A\) the selected edge set. The full value at \(y=1\) was computed independently of the truncation through \(y^3\). For the order-34 seed, reading hub to tip with `1` meaning same endpoint, the rows `000,011,101,110` gave full residue **842123266** at \(q=3\); their complements gave **979443765**. Their exactly-three-omission residues were **913446303** and **921105823**, respectively.

This rules out the complementary-routing hypothesis throughout the requested range, not at greater depths or for trees generally. Conjecture 2.11 remains unresolved.
