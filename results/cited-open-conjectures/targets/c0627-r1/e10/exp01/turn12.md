REPORT: The hypothesis holds throughout the tested stratum. For \(q=16,\ r=k=6\), all **3,465,626,528,064,069,600** labeled cap matrices on \(A\times A\) with 19 occupied cells, \(M\le15\), \(\sum M=186\), and \(\sum\lfloor M/4\rfloor=33\) admit an even 96-term zero sum. The same witness survives every cellwise \(+8W_{ij}\) twist. **No counterexample to Conjecture 1.1 occurs in this stratum.**

The exhaustive check covered **2,612,388,848,846,700** labeled \((S,B)\) assignments. Write \(B=2\mathbf1_U+\mathbf1_V\) and \(H=2B+\mathbf1_S\). The actual half-capacity is \(H\) or \(H-e_d\). For \(7\le |U|\le10\), subset enumeration certified a 48-term profile \(Y=\mathbf1_P+2\mathbf1_F+4\mathbf1_K\) with coordinate sums divisible by eight, omitting the loss cell from \(P\). For \(11\le |U|\le16\), integral margin-flow tests certified all losses: a margin pair \(R,C\) fits a capacity \(h\) exactly when \(C(J)\le\sum_i\min(R_i,h(i,J))\) for every column subset \(J\). Each margin had total 48 and was congruent modulo eight to a multiple of \((-1,1,1,1,-2)\). At \(|U|=15,16\), the heavy cells alone sufficed even after a loss. In every case \(X=2Y\) kills the twist contribution modulo 16.

One checkable certificate, with rows and columns in order \(000,011,101,110,111\), is:

```text
       M                      X
15 11 11 11 11          8  4 10  6  4
11 15 15  7 11          8  4 10  4  6
 0  7  7  7  0          0  6  6  4  0
 7  0  0  0 12          0  0  0  0  0
 0  7  7  7  7          0  2  6  2  6
```

Here \(X\le M\), \(\sum X=96\), and the six coordinate sums are \((32,48,64,64,48,64)\). For this \(M\), binomial-weighted enumeration gave the exact untwisted \(N_{96}=\texttt{36357833794958261355471910243428745074375919345}\). Its even-profile subtotal, valid under **every** twist, is \(\texttt{8990090127822309950455423874910139045620266}\). This rules out the tested family, not counterexamples elsewhere.
