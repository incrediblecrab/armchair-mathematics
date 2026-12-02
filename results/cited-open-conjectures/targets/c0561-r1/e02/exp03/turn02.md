REPORT:
**The middle-rank restriction hypothesis is ruled out.** No Sperner family \(\mathcal A\subseteq\binom{[7]}3\cup\binom{[7]}4\) satisfies \(105\delta_7(\mathcal A)\le -14\). The exhaustive search computed \(105h_0+90h_1+70h_2+42h_3-105|\mathcal A|\) from the trace tables.

| Missing trace on \(\{1,2,3\}\) | Rank 3 no larger: canonical sides searched | Rank 4 strictly smaller: canonical sides searched | Families meeting threshold |
|---|---:|---:|---:|
| \(\varnothing\) | 229,036 | 273,909 | 0 |
| \(\{1\}\) | 204,873 | 201,433 | 0 |

The two pins are exhaustive: if every triple is shattered, then \((h_0,h_1,h_2,h_3)=(1,7,21,35)\), giving \(105\delta_7=105(35-|\mathcal A|)\ge0\) by Sperner’s theorem. Otherwise, relabeling and complementation take a missing triple trace to one of the two pins.

Thus any \((10,4)\) counterexample with at least 211 members must, **for every choice of seven coordinates**, have a restriction that both meets the deficit threshold and contains a member outside ranks 3 and 4. No restriction survived to the extension stage; this does not settle the conjecture.
