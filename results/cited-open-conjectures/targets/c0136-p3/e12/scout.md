**The deficit test at \((g,p)=(18,13)\) can be closed in favor of Liu–Xu.** An explicit witness is
\[
I=\langle\tau_8^3\tau_{11}^3\rangle_{18},
\qquad 13^3 I\equiv 6\pmod {13}.
\]
Thus \(\nu_{13}(I)=-3\), and the ceiling stated in the question gives \(\nu_{13}(D_{18})=3\). This is not a counterexample. I have no counterexample from the other two hypotheses.

**Certificate.** The classical tools are Dijkgraaf’s two-point function, the Witten–Kontsevich string equation, and the Gel'fand–Dikii resolvent. The witness and residue below are deductions from those tools, not results I attribute to those authors.

Set all positive times except \(t_8,t_{11}\) to zero, and write \(u=F_{00}\), with \(x=t_0\). The reason to use these two times is that at genus 6 and \(x=0\), the dimension equation is \(7m+10n=17\). Its only solution is \((m,n)=(1,1)\). Hence
\[
[\epsilon^{12}]u|_{x=0}=A\,t_8t_{11},
\qquad A=\langle\tau_0^2\tau_8\tau_{11}\rangle_6.
\]
By the string equation, \(A=[z^8w^{11}](z+w)^2F_{6,2}(z,w)\). In Dijkgraaf’s two-point formula the only genus-6 term with a factor 13 in the denominator is
\[
\frac{6!}{2^6\,13!}(zw)^6(z+w)^5.
\]
Consequently \(13A\equiv \frac{6!}{2^6\,12!}\binom72\equiv1\pmod{13}\).

The needed denominator check is that **\(13^{\lfloor h/6\rfloor}[\epsilon^{2h}]u\) is 13-integral on this two-time slice**, also after \(x\)-differentiation. Here is a way to verify it without assuming the conjecture in any lower genus. In the classical resolvent formula, put \(D=\epsilon\partial_x\), \(B=(D^2+2u)^{1/2}=D+C\); then \(C\) has order \(-1\) and
\[
R_j=\frac{\operatorname{res} B^{2j-1}}{(2j-1)!!},
\]
where the residue takes the coefficient of \(D^{-1}\). Constructing the square root divides only by 2. For \(j=8,11\) the displayed denominator has exactly one factor of 13, and that factor can occur in \(R_j\) only starting at \(\epsilon^{12}\). To see the latter assertion, work modulo 13 and put \(T=D+sC\). Then
\[
\partial_s T^{13}=(\operatorname{ad}_T)^{12}C
\]
is divisible by \(\epsilon^{12}\), since each scalar pseudodifferential commutator supplies an \(\epsilon\). Thus modulo \(\epsilon^{12}\) the mixed terms vanish and \(B^{13}=D^{13}+C^{13}\). Multiply by \((D^2+2u)^{j-7}\): the first term is differential and the second has order at most \(-13+2(j-7)<-1\). Neither has a residue. The claimed bound now follows by induction on time degree in \(u=x+t_8R_8[u]+t_{11}R_{11}[u]\): every denominator factor of 13 costs at least six units of genus.

Now use the \(F_{11}\) density in the question. At genus 18 its explicit \(\epsilon^2\) and \(\epsilon^4\) terms have at most two denominator factors of 13 by that bound. In \(u^3/3\), three such factors require all three genera to be multiples of six. The genus-zero part of \(u\) vanishes at \(x=0\), so **only the split \(6+6+6\) survives**. It follows that
\[
13^3[\epsilon^{36}t_8^3t_{11}^3]F_{11}\big|_{x=0}
\equiv (13A)^3/3\equiv 1/3\pmod{13}.
\]
The two dilaton factors are 40 and 41. Restoring the labelling factor gives \(13^3I\equiv (3!)^2/(3\cdot40\cdot41)\equiv6\pmod{13}\), as claimed.

**For the two excess searches**, classical DVV gives a direct independent test on each *complete* integral. Use the integer normalization \(N=CI\) in the question. In normalized DVV the join multiplier is \(2d_j+1\), the nonseparating multiplier is \(12g\), and the ordered separating multiplier is \(\tfrac12\binom gh\). Thus at these odd primes one can recurse at fixed modular precision, grouping equal marks while retaining their multiplicities.

- **\((41,7)\):** For \(\tau_7^5\tau_8^6\tau_9^6\), \(\nu_7(C)=5+17=22\). Compute \(N\bmod 7^9\). A nonzero residue certifies excess directly; zero excludes this tuple. This avoids extracting and then undoing the two dilaton factors.
- **\((24,5)\):** For the proposed pivot tuple, \(\nu_5(C)=26\), so the direct test is \(N\bmod 5^{14}\). For a join with remaining exponent \(d\), the new normalization has valuation \(25+\nu_5(2d+3)\): the pivot removes \(5!!\) and the joined mark gains \(2d+3\). This specifies the precision for every candidate join as well, without inferring a counterexample from an isolated separating summand.
