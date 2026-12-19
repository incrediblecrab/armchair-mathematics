REPORT:

**\(R_{\mathrm{ord}}(\mathrm{MC}_7,\mathrm{AP}_5)=26\)**, exactly the conjectured value. No 26-vertex avoider exists. The counterexample search is therefore closed at \((7,5)\); it does not settle Conjecture 4.13 for other parameters.

**Upper bound.** The threshold test excludes exactly the blue \(\mathrm{AP}_5\): a conflict at \(b\) gives \(a<b<c<d<e\) with blue path \(a-e-b-d-c\), and every such path gives a conflict. An avoider has at most 72 blue edges by peeling, and every vertex has blue degree at least 5: its red neighbours in cyclic order after it split into five red-path rank classes, each a blue clique of size at most four. Thus at least 12 vertices have blue degree exactly 5, so the first is in positions 1–15. **All 15 branches were UNSAT**, with 452,202 independently checked RUP additions in total. Blue constraints used the original vertex order throughout.

**Lower bound.** On \([25]\), make the six consecutive blocks of four on \([24]\) blue cliques. For \(i=1,\ldots,5\), join vertex \(s_i\) in blue to the first three vertices of block \(i+1\), where \(s=(2,8,12,16,20)\). Join 25 in blue to \(1,3,4,24\); colour every remaining edge red. This gives 55 blue edges. Direct enumeration found **0 red \(\mathrm{MC}_7\)** among 480,700 seven-sets and **0 blue \(\mathrm{AP}_5\)** among 53,130 five-sets.

The 15 CNFs and checked proofs were written to `mc7_ap5_cert_l610a1uf/`. Manifest SHA-256: `e5a5c86678b2f21b659db72b39d765eabbf022567a8729b6b48d80fb65c4a6f2`.
