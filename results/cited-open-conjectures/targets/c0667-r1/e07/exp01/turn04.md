REPORT:

Every non-comet tree with a sign-changing nodal edge has \(g(T)>G_n\) for \(35\le n\le41\). The exact bucket test settled the hypothesis at all seven orders. **No counterexample survived.**

In the table, \([L,L+2]\) encloses \(2^{64}G_n\). The last column lists every join left by bucket pruning, before testing its exact resolvent. Each was already a balanced double comet; \(k=7\) was the unique winning parameter against **all** same-order comets, including the path.

| \(n\) | \(L\) | Coarse → refined bucket pairs | Surviving comet parameters \(k\) |
|---:|---:|---:|:---|
| 35 | 605434466932 | 12 → 2 | 6, 7 |
| 36 | 247167586112 | 9 → 3 | 6, 7, 8 |
| 37 | 100905744488 | 2 → 2 | 6, 7 |
| 38 | 41194597685 | 3 → 3 | 6, 7, 8 |
| 39 | 16817624080 | 2 → 2 | 7, 8 |
| 40 | 6865766280 | 2 → 2 | 7, 8 |
| 41 | 2802937346 | 2 → 2 | 7, 8 |

The screen covered every limb-order split: the proof of Lemma 5.1 gives \(\lambda_2>2\) for any contender with \(g\le G_n\), so both nodal limbs must have order at least six. For \(U=(L+2)2^{-64}\) and \(x=\min(r_1,r_2)+U\), I rejected bucket pairs by radius separation or by a certified lower bound \(R_1(x)R_2(x)\ge1\). At orders 35 and 36, retaining up to two misplaced edges and relocating the others to the original Perron maximum sharpened the radius bounds enough to eliminate every remaining non-broom bucket. From order 37 onward, the coarse bounds alone sufficed.

Of the 16 remaining joins, exact resolvents rejected six. Ranked integer continuant counts identified the other ten as seven winning-comet cuts and three strict losses: \((n,k)=(36,6),(38,8),(40,8)\). At odd orders even the winning cut is not strictly nodal: deleting the middle vertex leaves two identical limbs, so interlacing pins \(\lambda_2\) exactly to the smaller cut limb’s radius. Thus only the **even-order** winning comets attain \(G_n\) with a strict nodal edge. This settles the tested class, not the conjecture for arbitrary trees.
