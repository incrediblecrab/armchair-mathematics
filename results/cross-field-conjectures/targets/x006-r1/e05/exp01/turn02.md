REPORT:

**No counterexample exists in this family.** Of the \(3^{10}=59{,}049\) assignment pairs, exactly **378** pass all 36 grid points of all 256 templates. One such pair assigns the five goods to **\((2,1,3,2,1)\)** and the five chores to **\((2,1,3,1,1)\)**, in stream order. Over all templates and all nonempty grid points, the minimum tripled slack \(3(u_i(A_i)+R_i)-u_i(G)\) is **\((2,1,3)\)** by agent, where \(R_i\) is the largest single eligible repair. The empty prefix has slack zero. Thus this same pair works for every shuffle without knowing the interleaving.

Across all **64,512** template–shuffle cases, the number of fair maps ranged from **9,483 to 20,328**. The minimum occurred in three cases; one was `GGCCGCGGCC` with rows 2 and 3 both swapping goods positions 2–3 and chore positions 1–2. An independent disjoint-mask count from the signed prefix inequalities also gave **9,483** for that case. Per template, between **2,030 and 3,401** assignment pairs passed every grid point.

The fixed-shuffle obstruction is ruled out for these weights and adjacent swaps. This does not settle general mixed-manna existence or polynomial-time computability.
