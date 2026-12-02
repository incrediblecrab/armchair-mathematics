REPORT:

**\(\nu_7(D_{21})=7\).** The computation exhausted all 966,467 partitions of \(60\), corresponding to every admissible top-degree profile via \(a_i=\lambda_i+1\). None had \(\nu_7(I)<-7\).

- **17,866 profiles** had \(s=\nu_7(Q)\le7\), where \(Q=\prod_i(2a_i+1)!!\). Normalized DVV gives \(B=QI\) with dyadic denominator, so these pass automatically.
- **134,647 remaining profiles without \(\tau_2\)** were evaluated by normalized DVV modulo \(7^{23}\). Every \(B\) vanished modulo \(7^{s-7}\). Since \(s\le30\), the precision suffices for every test.
- **813,954 remaining profiles with \(\tau_2\)** were checked in increasing order of length. Distinguishing \(\tau_2\) makes the DVV denominator \(15\), a unit modulo \(7\). After scaling by \(7^8\), the handle and splitting terms vanish modulo \(7\): the handle has genus \(20\), and each nonzero split has positive genera \(h,21-h<21\), with combined denominator exponent at most \(\lfloor h/3\rfloor+\lfloor(21-h)/3\rfloor\le7\) by Corollary 2.3. Every join is a previously checked shorter profile.

The bound is sharp. For \(I=\langle\tau_3^7\tau_{47}\rangle_{21}\), the modular computation confirms \(7^8I\equiv7\pmod{49}\), so \(\nu_7(I)=-7\). This rules out a counterexample at \((g,p)=(21,7)\); it does not settle the conjecture for other pairs.
