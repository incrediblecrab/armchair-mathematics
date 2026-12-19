REPORT:

**No counterexample occurs in any of the three proposed template families, at any rank in the prescribed progressions.** For \(G=C_3^r\), the target in each experiment is \(D=2r+1\), divisible by 3. Each marked sequence has length \(2D-1\), so a counterexample at \(k=D/3\) requires \(N_D=0\). The closest result was **\(N_D=1\)**.

**Block twists.** For \(h=9a+5\), \(r=2h\), all \(9^4=6{,}561\) twists admit a \((4h+1)\)-term zero sum for every \(a\ge0\). At \(h=5\), the minimum indexed count was **1,353,769**, attained by four twists. All 6,480 twists not of the form \((x,-x,y,-y)\) admit an unmarked witness at every rank: the transfer computation certified both parities of \(a\) by inserting an 18-site closed walk of length 72 at a visited carry. For the 81 signed twists, let \(A\) be the square matrix of positive columns. Selecting two terms from each doubled \(\pm\) pair realizes every coefficient in \(\mathbb F_3\). If \(A\) is invertible, this cancels the mark. If \(A\) is singular, use a nonzero kernel vector and select three terms instead of two at one nonzero coefficient. This gives the target without the mark.

**Width-two scalar templates.** The exact transfer computation gave these branch classifications over **all** \(r=9a+7\), not just the first few ranks:

| Without mark | With mark | Template/mark choices |
|---|---|---:|
| Every rank | Every rank | 1,348 |
| Every rank | No rank | 65 |
| No rank | Every rank | 72 |

The minimum at \(r=7\) was **\(N_{15}=1\)**. One minimizer extends to every prescribed rank: take templates \((1,0),(0,0),(0,0),(0,1)\) and mark \(0\). The sequence is \(0^{[2r+1]}\prod_{i=1}^r e_i^{[2]}\). A zero sum cannot use either copy of any \(e_i\), so the unique target subsequence consists of all the zeros.

**Rational two-atom variant.** Both branches had witnesses for all 4,914 normalized coprime pairs tested at \(r=7\). There is also a degree-independent certificate. Write \(A_i=X^ig\), \(B_i=A_i+A_{i+1}\), with cyclic indices. Either full \(g\)-orbit can be canceled by a full orbit of \(f\) or \((1+X)f\): their orbit sums are opposite nonzero multiples of the all-ones vector because \(fg\) is a unit. Starting with the full \(B\)-orbit and its canceling orbit, replace \(B_0\) by \(A_0,A_1\). This preserves the sum and raises the length from \(2r\) to \(2r+1\). For a marked witness, start with the full \(A\)-orbit and its canceling orbit; replace \(A_{-1},A_2,A_3\) by \(B_{-1},B_0,B_2\) and the mark \(A_0-A_1\). The sum changes by \(3A_0=0\).

These exact obstructions rule out the proposed search families, not counterexamples to the conjecture in general.
