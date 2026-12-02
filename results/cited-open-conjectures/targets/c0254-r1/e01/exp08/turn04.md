REPORT:

**No counterexample: both shifted-pentagon families admit exact 2-bisections for every odd arm length \(n\ge3\)** under the triangle, square, and adjacent-two-vertex four-arm closures. The proposed imbalance obstruction is dead for these families. This does not settle Conjecture 1.2 for other cubic graphs.

The exact arm computations found the same support for either color of the core neighbor: with a black socket, every odd imbalance \(D=|B|-|W|\) from \(1-2n\) to \(2n-1\) occurs, and no other value occurs. This was exhaustive for odd \(3\le n\le31\) with shifts \((0,1,1,-1,-1)\), and for odd \(3\le n\le17\) with shifts \((0,1,2,0,3)\). For example, the nearest-shift triangle with lengths \((3,5,7)\) realizes every even imbalance from \(-28\) to \(28\), including a \(78{:}78\) bisection.

**All-length certificate.** Write \(n=1+2k\) and color the sheets in cyclic order \(F(AC)^k\), with sheet zero marked. Each pair below gives the outer and inner black-vertex masks: bit \(j\) colors spoke position \(j\) black, with pentagon steps 1 and 2 respectively. Color the socket black.

| Spoke shifts | \(F\) | \(A\) | \(C\) | Arm \(D\) |
|---|---|---|---|---:|
| \((0,1,1,-1,-1)\) | \((22,24)\) | \((9,24)\) | \((22,7)\) | \(+1\) |
| \((0,1,2,0,3)\) | \((26,6)\) | \((9,6)\) | \((26,7)\) | \(+1\) |

Each repeated pair contributes zero imbalance. At \(n=3,5,7\), direct neighbor counts gave maximum monochromatic degree **one** throughout the arm, even with a black core neighbor. This covers all larger odd lengths: each spoke check uses a window of at most four consecutive sheets, and inserting further \(AC\) pairs after \(k=3\) introduces no new cyclic four-sheet window, including windows crossing the marked sheet.

For the triangle, color the core \(B,B,W\) and its sockets \(W,W,B\), complementing the arm certificate for each white socket. The core contributes \(+1\) and the arms contribute \(-1\). Every attachment edge is bichromatic, so no monochromatic degree increases. For the square, alternate core colors; for the two-vertex core, color its ends oppositely and attach two arms to each. In both cases the core and arm totals are separately zero. Thus every closure above has **minimum \(|D|=0\)**, even if the two shift choices are mixed across arms.
