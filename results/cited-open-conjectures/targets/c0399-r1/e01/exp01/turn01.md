REPORT:

**The hypothesis is confirmed: there are 4 strict red mutations, not \(h_\Gamma n=3\cdot2=6\).** This refutes the statement on the full state space. The labeling is nongeneric, so it does not refute a version restricted to generic labelings.

Take the coefficient-free \(A_2\otimes A_1\) quiver with its single arrow \(w\to b\) in the \(\Gamma\)-direction. Set \(b(1)=-1\) and \(w(0)=0\). Equation (2.2) gives \(b(-1)=\max(w(0),0)-b(1)=1\), so the state before the first black mutation is \((1,0)\).

One belt step sends \((b,w)\) to \((b',w')\), where \(b'=\max(w,0)-b\) and \(w'=\max(b',0)-w\). Since both \(\Delta\)-sums are zero, the two \(\Gamma-\Delta\) differences are \(w\) and \(b'\). Each positive difference counts as one strict red mutation.

| State \((b,w)\) | Differences (black, white) | Next state | Strict reds |
|---|---|---|---:|
| \((1,0)\) | \((0,-1)\) | \((-1,0)\) | 0 |
| \((-1,0)\) | \((0,1)\) | \((1,1)\) | 1 |
| \((1,1)\) | \((1,0)\) | \((0,-1)\) | 1 |
| \((0,-1)\) | \((-1,0)\) | \((0,1)\) | 0 |
| \((0,1)\) | \((1,1)\) | \((1,0)\) | 2 |

The five states are distinct before the return, so the least period is five belt steps, exactly \(h_\Gamma+h_\Delta=3+2\) as in Theorem 1.1. The ten mutations comprise **4 red, 2 blue, and 4 ties** under the quoted strict rule.
