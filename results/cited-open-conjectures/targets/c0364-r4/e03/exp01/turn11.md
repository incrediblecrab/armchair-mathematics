REPORT:
**No counterexample exists in ranks four or five.** The minimal-generator search exhausted both ranks without a partition-size cutoff. At rank six it also ruled out every fiber of dimension at most five. The evidence favors the conjecture; it does not settle it in general.

The counts below are over representatives of dominance-wall faces up to symmetry, excluding proper Horn equalities. Here \(d\) is the fiber dimension.

| Rank | \(d=2\): minimal interior tableaux | \(d\ge3\): minimal relative-interior boundaries |
|---|---:|---|
| 4 | 2; base counts 6 and 7 | 21 at \(d=3\); all had at least 4 tableaux |
| 5 | 27; base counts 6–9 | 157, 226, 176, 295 at \(d=3,4,5,6\); all had at least 4 tableaux |
| 6 | 227; base counts 6–10 | 1,245, 2,652, 4,200 at \(d=3,4,5\); all had at least 4 tableaux |

**Why this rules out whole faces:** Subtracting a minimal boundary leaves a semigroup element, so translating by one of its integral hives injects the smaller fiber’s tableaux into the larger fiber. At \(d=2\), the analogous subtraction starts with an interior integral tableau. Every minimal such tableau already had base coefficient at least 6. Thus a base-three fiber has no interior lattice point, and Ehrhart reciprocity and polynomiality force \(H(M)=\binom{M+2}{2}\). At \(d=1\), polynomiality forces \(H(M)=2M+1\). Proper Horn equalities reduce by factorization to lower ranks: at base coefficient 3, only one factor can be 3, and the factors equal to 1 stay 1 under stretching.

**Explicit base-three control:** Take \(\lambda=(2,1,1,0)\), \(\mu=(3,2,1,0)\), \(\nu=(4,3,2,1)\). The three LR tableaux, with rows separated by slashes, are `11/22/3/1`, `11/12/3/2`, and `11/12/2/3`. At scale \(M\), let \(x\) be the number of ones in row two and \(y\) the number of twos in row three. Content fixes the other entries, and the tableau inequalities reduce to \(0\le y\le x\le M\). This gives exactly \(\binom{M+2}{2}\), starting \(3,6,10\).

The proposed search is therefore exhausted as a source of counterexamples through rank five. **At rank six, only dimensions \(6\)–\(10\) remain incompletely searched; no violating dilation was found.**
