REPORT:
At \(n=8211\), the zero vector is the **only** ternary solution of \(B\cdot a=H\cdot a=0\). This verifies the rigidity hypothesis and implies \(\Delta(8212)\le 3\). No counterexample was found.

For \(y=-1,0,1\), the linked seed counts were \(720,5625,720\). Extending through \(a_{20}\) and testing both rows modulo \(8191\) left \(18,33,18\); modulo \(2\), only the middle 33 survived. The joins modulo \(8179\) and \(4093\) then forced \(a_0,\ldots,a_{32}\) and \(a_{4093},\ldots,a_{4105}\) all to zero.

Any nonzero solution therefore has a first nonzero index \(33\le t\le4092\), with \(a_t=1\) after sign normalization. All **4,060** branches were excluded: 11 by sparse modular rows, and \(3799,192,49,9\) at the first, second, third, and fourth joins, respectively. As an independent integer check, among all \(3^{20}=3,486,784,401\) vectors supported on \(4073,\ldots,4092\), only zero satisfied even \(B\cdot a=0\).

For the transfer, a deficit-four profile at \(8212\) would have degree at most \(8208\). Both overlapping restrictions to \(8211\) variables would thus have vanishing moments through order two. Rigidity makes both restrictions palindromic. Composing their reflections gives \(F(k)=F(k+2)\); the first reflection also gives \(F(0)=F(8211)\), equating the two parity classes. The profile would be constant, a contradiction. This supports the conjecture at the new size without proving it in general.
