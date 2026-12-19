REPORT:

No counterexample. The exact maxima are **1,024 at order 29** and **8,192 at order 35**, one below each pass mark. In both cases a full base cube attains the maximum: all omissions \(X\subseteq D+p\) share witness \(p\), including for self-pairs.

**Order 29.** Assigning omissions to the first containing cube at shifts \(0,1,8\) gave disjoint parts of sizes \(1,024,960,784\). Branching on the third part and completing by matching, with all 29 shifts available as witnesses, gave optimum **1,024**. A separate count explains why no strict win is possible: an omission with only one witness forces the whole family into that witness’s cube. After removing all such omissions, the three parts contain only \(376+312+136=824\) words in total; their exact compatible maximum is **376**.

**Order 35.** For the specified columns \(\mathbb Z/7,\{0,1,3\},-\{0,1,3\}\), the maximum is **8,192 for every choice of two base shifts and five distinguished shifts**. Each base cube contains exactly 1,729 omissions with at least two witnesses. For five distinguished shifts \(T\), let \(c(U)=2^{|\bigcap_{t\in U}(D+t)|}\). The number of omissions in at least three distinguished cubes is exactly
\[
\sum_{\substack{U\subset T\\|U|=3}}c(U)
-3\sum_{\substack{U\subset T\\|U|=4}}c(U)+6c(T).
\]
Over all 46,376 five-shift choices containing \(0\), which suffice by translation, its maximum was **640**, attained at \(T=\{0,15,20,25,30\}\). Thus a family without a single-witness omission has size at most \(2(1,729)+640=4,098\); one with such an omission lies in a single cube. For the nonempty exception pool with bases \(0,5\) and \(T=\{0,1,5,6,11\}\), requiring an omission outside both bases gave exact optimum **1,327**: one selected exception plus 2,147 surviving base words minus a matching of size 821.

These pools attain the conjectured densities \(2^{-19}\) and \(2^{-22}\), respectively, but cannot exceed them. This rules out the proposed construction, not unrestricted families for either target or the conjecture in general.
