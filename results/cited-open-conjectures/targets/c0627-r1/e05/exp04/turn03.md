REPORT:

**No counterexample exists in either proposed lift family.** Every tested sequence of length \(75\) at \(q=8\) has \(N_{40}>0\), and every tested sequence of length \(155\) at \(q=16\) has \(N_{80}>0\). This exhausts the hypothesis, not Conjecture 1.1.

The exact test used the bounded sumset \(D_\ell\) from the hypothesis. A parity mask is **universal** if its target belongs to \(D_\ell\) for all 32 possible values of the XOR of its odd terms’ twist labels. One such mask certifies a witness for every labeling; the selected counts may depend on the XOR.

- **\(q=8\):** Of all \(\binom{27}{10}=8{,}436{,}285\) heavy supports, \(8{,}429{,}408\) admitted an all-even witness, unaffected by twists. The remaining \(6{,}877\) formed 104 coordinate-permutation orbits. Every orbit had at least **467 universal masks**. For example, encoding \(e_i\) as bit \(i-1\), the heavy support \((0,3,10,11,12,13,18,19,20,21)\) has a universal mask selecting odd counts on heavy vertices \(0,3\) and singletons \(1,2\).
- **\(q=16\):** The empty mask failed, but **480 of 512** eligible masks were universal. The mask with odd vertices \(4,8,29,17\) alone sufficed. For each of its 32 twist XORs, a verified 80-term profile contributed at least **\(32{,}386{,}091{,}346{,}984{,}375\)** indexed zero sums. For example, at XOR \(31\), take basis counts \((8,10,11,11,10)\), corresponding complement counts \((14,15,0,0,0)\), and only singleton \(17\). The untwisted sum is \((24,24,40,40,40)\); the twist adds \(8\) in each coordinate modulo \(16\), giving zero.

The all-even obstruction is real in both searches, but in neither family can the twists eliminate all mixed-parity witnesses.
