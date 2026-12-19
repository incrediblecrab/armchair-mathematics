REPORT:

**The five-cycle complement hypothesis is ruled out for every \(q=2^n\ge8\).** Every proposed cap vector of total \(10q-5\) admits a zero-sum subsequence of length \(5q\). This excludes the entire support family, not a counterexample on some other support.

I ordered the types as six pairs \((p_i,u-p_i)\), with \(p_0=u\) and \(p_i=v_i\) for \(1\le i\le5\), followed by \(e_1\). At modulus 4, exact enumeration found **6,298** multiplicity vectors in \(\{0,1,2,3\}^{13}\) of length 20 with all five coordinate sums divisible by 4. Taking their coordinatewise upward closure left 383,524 maximal witness-free cap vectors \(b\). Of those, exactly **132 had sum 28, six had sum 30, and all others had sum at most 27**.

Write \(q=4D\). Any modulus-4 witness below \(\lfloor m/D\rfloor\) scales by \(D\) to the required witness. Otherwise \(m_i\le D(b_i+1)-1\) for some witness-free \(b\). A box with \(\sum b_i\le27\) has maximum length \(40D-13\), below the target \(40D-5\). The two remaining cases were resolved as follows:

- **Sum 28:** The total deficit of \(m\) from the box’s upper corner is \(D-8\), so the box is irrelevant unless \(D\ge8\). Let \(j\) have largest deficit. Every other deficit is at most \((D-8)/2\), so \(m_i\ge(D/2)(2b_i+\mathbf1_{i\ne j})\). For **all \(132\cdot13=1,716\) choices** of \((b,j)\), the computation found a length-40 witness under caps \(2b_i+\mathbf1_{i\ne j}\) and checked its five coordinate sums directly modulo 8. Scaling by \(D/2\) finishes this case.
- **Sum 30:** Each of the six boxes has one low pair \(\ell\) and a low singleton, with caps \(a,b,c\le D-1\); the ten high caps have total deficit \(H=a+b+c-5\) from \(q-1\). Put \(A=\{1,3,5\}\). Try three patterns of pair differences (plus count minus minus count): \(d_i=a\), \(d_i=-b\), or \(d_i=c(\mathbf1_{\ell\in A}-\mathbf1_{i\in A})\), using respectively \(0,0,c\) singletons. In each pattern change one nonzero high difference to \(d_i-\operatorname{sgn}(d_i)q\). If no changed difference fits its cap, the first two patterns force \(H\ge5(a+b)\), and the third forces \(H\ge3c\). This is impossible: it gives \(H+5=a+b+c\le8H/15\).

For a fitting pattern, every unchanged high difference fits because each high cap is at least \(q-1-H\ge D+7\). The minimum length is even and at most \(q+4(D-1)\). Adding equal counts within pairs reaches every even length up to at least
\[
10(q-1)-[q+3(D-1)]-2H\ \ge\ 5q+7D+9.
\]
Thus length \(5q\) is attainable. To check the sum, put \(W_i=2p_i-u\). Directly, \(\sum_iW_i=0\) and \(\sum_{i\in A}W_i=2e_1-u\). If pair \(j\) was changed, twice the selected coordinate sum at length \(5q\) is therefore \(5qu\pm qW_j\), divisible coordinatewise by \(2q\).

For a concrete check, at \(q=64\) take caps \((1,1,62,62,62,62,62,62,62,62,62,62,13)\). The selected counts \((1,1,62,11,62,62,41,54,0,0,0,13,13)\) have length **320** and ordinary coordinate sum **\((192,192,128,128,128)\)**, zero modulo 64.
