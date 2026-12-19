REPORT:

**No counterexample.** The reserve argument rules out every ten-site construction in \(C_5^7\), regardless of its relation code. The proposed 13-site family in \(C_q^6\) attains the minimum support for avoiding a \(q\)-sum, but it contains a \(6q\)-sum for every \(q=5^a\ge25\). The unrestricted conjecture remains undecided.

**Why ten sites cannot work.** Let \(G\) be a 5-group of exponent \(q\), with \(D=D(G)\le6q\). If a sequence of length \(6q+D-1\) contains a \(q\)-sum, reserve it. Lift the remaining \(5q+D-1\) terms as \((g,1)\) to \(G\oplus C_{5q}\). Their number equals the enlarged Davenport constant and is less than \(11q\), so they contain a zero-sum of length \(5q\) or \(10q\). A \(5q\)-sum joins the reserve.

Inside a \(10q\)-sum \(U\), it suffices to find a zero-sum of length \(4q\), \(5q\), or \(6q\): take its complement in \(U\), join the reserve, or use it directly, respectively. While the accumulated length is below \(4q\), at least \(7q\) terms of \(U\) remain. Lift exactly \(D+q-1\le7q-1\) of them to \(G\oplus C_q\) to extract a zero-sum of length \(jq\), \(1\le j\le6\). If \(j\ge4\), we are done; otherwise add the block. The first accumulated length reaching \(4q\) is at most \(6q\). Thus a critical-length \(6q\)-avoider cannot contain a \(q\)-sum. In \(C_5^7\), \(D=29\), so its 58 terms would require at least \(\lceil58/4\rceil=15\) sites.

**Exact family test.** In \(C_q^6\), take \(q-1\) copies of each \(e_i\) and \(e_i+e_{i+1}\) (indices cyclic), and six zeros. Here \(D=6q-5\), \(K=6\), and the length is \(12q-6\). A \(q\)-sum on Boolean sites must be constant in every coordinate, so all its terms must come from one site. No site has \(q\) terms; hence \(N_q=0\). Thirteen sites are necessary because twelve can hold only \(12(q-1)\) terms without a monochromatic \(q\)-sum.

For the indexed count, each edge-pick vector \(y\in\{0,\ldots,q-1\}^6\) forces the axis picks \(x_i=(-y_{i-1}-y_i)\bmod q\). With \(s=6q-\sum_i(x_i+y_i)\), I summed \(\binom6s\prod_i\binom{q-1}{x_i}\binom{q-1}{y_i}\) over \(0\le s\le6\). The exact results were:

```text
q=25,  length=294,  N_25=0,  contributing multiplicity profiles=25,975,880
N_150=34911324126542730393390516848752020620497992130842303434610802062382080

q=125, length=1494, N_125=0, contributing multiplicity profiles=85,209,556,400
N_750=1287004374006760432040656865058481990779037228192978136083395086202777684153860849566114050490902454187263777713301409954481850803995577201703797858297699612273500252246574307934338275526598290738348523692193946805306479020697863344248260358330163124823936616475755154705214635472825104408467222063633906697599721986796315321653538994110508188270491368046936954033347340728981617310080
```

The obstruction to a counterexample persists at every scale: taking one copy of each edge, \(q-2\) copies of each axis, and all six zeros gives length \(6q\) and coordinate sums exactly \(q\). This single profile contributes \((q-1)^{12}\) indexed witnesses.
