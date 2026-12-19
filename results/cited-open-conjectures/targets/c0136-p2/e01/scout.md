**The proposed shortfall at \((g,p)=(24,17)\) does not occur.** An explicit witness, with an exact modular certificate, is
\[
17^3\big\langle\tau_8^3\tau_{49}\big\rangle_{24}\equiv 13\pmod {17}.
\]
The exponents sum to \(73=3\cdot24-3+4\), and all are at least two, so this integral occurs in the definition of \(D_{24}\). Its reduced denominator has valuation exactly three. Together with the stated Minkowski upper bound, this proves \(\nu_{17}(D_{24})=3\). I have no counterexample to the conjecture from the other two families.

**Certificate.** Use the Liu–Xu \(n\)-point recursion. For a set \(A\) of marks, write \(S_A=\sum_{i\in A}x_i\), let \(F_{g,A}\) be the ordinary descendant polynomial with the standard unstable conventions, and set
\[
H_A(z)=e^{-S_A^3z/24}\sum_{g\ge0}F_{g,A}z^g,\qquad H_{g,A}=[z^g]H_A(z).
\]
This choice of exponential removes the genus-lowering term from the recursion. The singleton is \(H_{\{i\}}=x_i^{-2}\); for two or more marks the recursion becomes
\[
(2g+|A|-1)H_{g,A}
=\frac1{S_A}\sum_{\{I,J\}} S_I^2S_J^2
[z^g]\left(e^{-S_I S_J S_Az/8}H_I(z)H_J(z)\right),
\]
where the sum is over **unordered**, nonempty splits. In particular,
\[
H_{g,\{1,2\}}=\frac{(-x_1x_2 S_{\{1,2\}}/8)^g}{S_{\{1,2\}}(2g+1)g!}.
\]

Here is why only a few terms matter. Through genus 24, the two-mark expression has a single factor of 17 in its denominator at genus 8 and not again until genus 17; it never has two. In a three-mark split, a factor of 17 from the exponential's \(k!\) cannot coexist with one from the two-mark child: that would cost genus at least \(17+8=25\). Thus a three-mark term can reach depth two only at genus 16, where the outer divisor is \(34\). At four marks and genus 24 the outer divisor is \(51\). To reach depth three, a \(1+3\) split must use the genus-16 triple, and a \(2+2\) split must use two genus-8 pairs. **In both cases the exponential contributes its degree-eight term.**

Explicitly, put \(c=(-1/8)^8/8!\equiv4\pmod {17}\), and write \(R_A=17^{|A|-1}H_{8(|A|-1),A}\bmod17\). The surviving terms just identified give, for \(2\le |A|\le4\),
\[
R_A=\frac{c}{|A|-1}S_A^7
\sum_{\{I,J\}}S_I^{10}S_J^{10}R_I R_J,\qquad R_{\{i\}}=x_i^{-2}.
\]
Using \(S_I^{17}=\sum_{i\in I}x_i^{17}\) in characteristic 17 gives
\[
R_A=\left(\prod_{i\in A}x_i^8\right)
\begin{cases}
c S_A^7 & |A|=2,\\
c^2 S_A^{24} & |A|=3,\\
c^3 S_A^{41} & |A|=4 .
\end{cases}
\]
The coefficient of \(x_1^8x_2^8x_3^8x_4^{49}\) is therefore \(c^3=13\bmod17\). It is unchanged on passing from \(H_{24,A}\) back to \(F_{24,A}\): in the defining exponential, terms of degrees \(1\) through \(16\) multiply lower-genus descendants of depth at most two by the Minkowski bound, and degrees \(17\) through \(24\) multiply 17-integral descendants by coefficients of depth only one.

**Techniques for the two remaining tests:**

- **First factorial jump:** The same Liu–Xu recursion specializes directly to \(p\) unit variables and one \(x\). Orient each split by putting \(x\) on the first side; choosing \(j\) of the unit variables for that side gives multiplicity \(\binom pj\), with no factor of \(1/2\). Use exact rationals through the outer division by \(p^2\), rather than reducing its numerator modulo \(p\). String and dilaton extend the denominator bound to the profiles containing zeros or ones that occur before cyclic-orbit cancellation. A smaller instance for checking the computation is \(\langle\tau_6^5\tau_3\rangle_{10}\) at \(p=5\).
- **Two large insertions:** The Witten–Kontsevich KdV free energy gives an independent formulation of the proposed recursion. Differentiate the genus-\(g\) free energy twice in \(t_{62}\), then set all times except \(t_2\) to zero. The desired integral is \(m![t_2^m]\) of that series, with **no extra \(2!\)**. Mixed derivatives give the \((61,63)\) and \((60,64)\) controls in the same normalization. The classical Itzykson–Zuber genus expansion is a route to this specialization; the DVV divisor \(125!!\) alone gives no certificate about the reduced denominator.
