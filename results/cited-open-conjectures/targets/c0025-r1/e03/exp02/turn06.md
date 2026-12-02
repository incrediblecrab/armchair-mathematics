REPORT:

Neither the Lyons nor the Thompson group acting on its involutions is a counterexample. The stabilizer computations give these **certified lower bounds**, not exact values of \(\delta\):

| Group | Lower bound for \(\delta\) | Excess over \(89/325\) |
|---|---:|---:|
| \(\mathrm{Ly}\) | \(1279/4224\) | \(39739/1372800\) |
| \(\mathrm{Th}\) | \(223821/802816\) | \(1291201/260915200\) |

Both groups have a single ATLAS involution class \(2A\). Fix \(z\) in it, put \(H=C_G(z)\), and let \(F(g)\) count the involutions commuting with \(g\). Write \(a\) for the proportion of \(h\in H\) with \(z\in\langle h\rangle\). Every even-order element has exactly one involution in its cyclic subgroup, so counting it at that involution shows that \(a\) is exactly the even-order proportion in \(G\). Counting each odd-order fixer at its \(F(g)\) fixed points with weight \(1/F(g)\) then gives
\[
\delta=1-a-\frac1{|H|}\sum_{\substack{h\in H\\ |h|\text{ odd}}}\frac1{F(h)}.
\]

**Lyons.** Enumerating cycle types in \(H=2.A_{11}\) gives \(a=131/256\), odd-order proportion \(63/256\), and order-11 proportion \(1/11\). For \(P=\langle h\rangle\) of order 11, \(N_G(P)\) is transitive on its fixed involutions by Sylow conjugacy in their stabilizers. Thus \(|N_G(P)|=110F(h)\), since \(|N_H(P)|=110\). The Sylow congruence gives \(F(h)\equiv |G|/110\equiv3\pmod{11}\). Using \(F(h)\ge3\) for order 11 and \(F(h)\ge1\) elsewhere gives
\[
\delta\ge1-\frac{131+63}{256}+\frac1{11}\left(1-\frac13\right)=\frac{1279}{4224}.
\]

**Thompson.** For \(H=2_+^{1+8}.A_9\), enumeration over the 512 lifts of each quotient representative gave \(a\le18731/32768\) and odd-order proportion at most \(5403/32768\). These maxima cover the deleted and half-spin module cases and both central twists for each outer action (\(H^2(A_9,C_2)=C_2\)). The order-7 elements form one \(H\)-class with centralizer order 56, so their proportion in \(H\) is \(1/56\) and \(F(h)=|C_G(h)|/56\). A Sylow 7-subgroup containing \(h\) has order 49 and is abelian, hence \(7\mid F(h)\). Consequently
\[
\delta\ge1-\frac{18731+5403}{32768}+\frac1{56}\left(1-\frac17\right)=\frac{223821}{802816}.
\]

The ordinary GAP tables were unavailable, so the complete odd-centralizer class lists were not verified. The strict lower bounds nevertheless exclude both proposed actions; they do not settle the universal inequality.
