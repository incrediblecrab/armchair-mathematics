REPORT:

Neither \(\mathrm{Co}_1\) action is a counterexample. For **each norm separately**, 15 conjugacy classes certify
\[
\delta\ \ge\ \frac{406031}{1441440}
=\frac{89}{325}+\frac{56491}{7207200}
>\frac{89}{325}.
\]
The norm-4 and norm-6 action degrees, computed as the stabilizer indices, are \(98\,280\) and \(8\,386\,560\), respectively. These are also the identity values of the induced trivial characters.

The certificate uses a Leech-lattice lift \(A\) of each representative \(g\). If \(g\) fixes an antipodal pair \(\{\pm v\}\), then \(Av=\pm v\), so \(A^2v=v\). Thus **nonzero \(\det(I-A^2)\) certifies a miss for both norms**. The projective centralizers were counted by enumerating possible images of a spanning set of shortest vectors, retaining lattice isometries conjugating \(A\) to \(A\) or \(-A\), modulo central inversion.

| \(\det(I-A^2)\) | Witnesses \((|g|,\ |C_{\mathrm{Co}_1}(g)|)\) |
|---:|:---|
| 1 | \((14,168),(26,52),(28,28),(30,60),(35,35),(39,39),(40,40),(42,84),(60,60)\) |
| 9 | \((33,33),(36,36)\) |
| 25 | \((15,180)\) |
| 49 | \((21,63)\) |
| 81 | \((24,96)\) |
| 169 | \((13,156)\) |

All 15 element orders differ, so the classes are disjoint. Summing \(|\mathrm{Co}_1|/|C_{\mathrm{Co}_1}(g)|\) gives exactly \(D_0=1\,171\,180\,399\,140\,864\,000\) witnessed derangements in each action, with \(325D_0-89|\mathrm{Co}_1|=10\,591\,493\,938\,421\,760\,000>0\).

Additional classes gave stronger separate lower bounds: \(30815388937/87178291200\) for norm 4 and \(345251332793/929901772800\) for norm 6. The stored GAP fusions were unavailable, so these are **lower bounds, not complete derangement proportions**. They settle both proposed actions, not Question 2.24 in general.
