REPORT:
**The antipodal family contains a \(k\)-balanced cycle for every \(1\le k\le 2t\), so it cannot refute Conjecture 1.2.** At the first parameter of interest, \((c,r,k)=(5,4,2)\), it has exactly **1,153,344** directed 2-balanced cycles, counted up to rotation.

Label vertices \((a,s,i)\) by class \(a\in\mathbb Z/5\), sign \(s\in\{0,1\}\), and clone \(1\le i\le t\). Between equal signs, direct \(a\to b\) when \(b-a\in\{1,2\}\pmod 5\); reverse the direction between opposite signs. Every vertex has \(t\) outneighbors and \(t\) inneighbors in each other class, so \(d^+=d^-=4t\). Opposite-sign anchors in one class do have disjoint outneighborhoods.

**Exact count.** Of 35,160 rooted class words visiting each class twice with cyclically adjacent classes distinct, 16,340 have even flip parity. Including both initial signs, the counts by number \(h=0,\ldots,5\) of classes revisited with the same sign are
\[
H=(3740,7800,9600,8200,3000,340).
\]
Each such word admits \(t^{10-h}(t-1)^h\) distinct-vertex clone assignments. Dividing by ten roots gives the full polynomial
\[
C_2(t)=3268t^{10}-6530t^9+5560t^8-2360t^7+470t^6-34t^5.
\]
Independent Hamilton-cycle counts on induced two-per-class subsets give \(C_2(1)=374\) and \(C_2(2)=1{,}153{,}344\). The fraction of rooted walks that are simple increases to one: it is \(\sum_h H_h(1-1/t)^h/32680\).

**Certificate for every \(k\).** Write \(k=2q+e\), \(e\in\{0,1\}\). Take \(q\) copies of the ten-position block \(\bigl((-j\bmod5,j\bmod2)\bigr)_{j=0}^{9}\), then append \((0,0),(1,0),(2,0),(3,0),(4,0)\) if \(e=1\). Read cyclically, assigning a fresh clone at each occurrence of a signed class. The ten-position block steps backward and flips sign, including its exit \((1,1)\to(0,0)\); the five-position block steps forward without flipping, including its exit \((4,0)\to(0,0)\). Each class uses \(q+e\) clones of sign zero and \(q\) of sign one, neither exceeding \(t\). Thus the cycle is simple and visits every class exactly \(k\) times. This rules out the proposed obstruction throughout the family, not in arbitrary regular multipartite tournaments.
