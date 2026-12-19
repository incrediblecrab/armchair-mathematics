REPORT:

All five graphs fail \(k\)-extendability. Their minimum degrees are \(20\) at \(k=9\) and \(22\) at \(k=10\), but the same two-vertex exchange produces a \(k\)-matching that cannot extend. None is a counterexample to Conjecture 1.1.

Label each half \(A,B\) locally from \(0\) to \(2k-1\), with separators \(0,1,2\), first triangle \(3,4,5\), and the other four cliques in consecutive blocks, largest last. Take
\[
S=(A\setminus\{A_0,A_3\})\cup\{B_3,B_4\}.
\]
The exact perfect-matching counts \((p(S),p(V-S))\) are **\((1944,0)\)** at order 36 and **\((9720,0)\)** in all four order-40 cases.

An explicit \(k\)-matching on \(S\) pairs \(A_4A_5\), then pairs \(A_1,A_2,B_3,B_4\) respectively with \(A_6,A_9,A_{12},A_{15}\). Pair the remaining vertices consecutively within each \(A\)-clique. This matching survives every proposed deletion. It cannot extend: removing the four vertices \(\{A_3,B_0,B_1,B_2\}\) from \(V-S\) leaves six odd components—the singletons \(A_0,B_5\) and the four remaining \(B\)-cliques. Four vertices cannot supply a matching partner to all six components.

The exchange census locates the first failure: exchanging zero or one vertex each way from \(A\) never breaks complementary matchability. Exchanging two gives exactly **945** labeled sets with \(p(S)>0=p(V-S)\) at order 36 and **1,464** in each order-40 case. No graph survives to the edge-minimality test.
