REPORT:

**No counterexample.** Two successive two-cell seams do not produce a negative linear coefficient in either proposed family: the full glued shape has \(F'(0)>0\) for all admissible rectangle dimensions below and for all strip lengths \(E,N\ge1\), where \(F(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\). Every positive-degree coefficient was also strictly positive in every full interpolation performed. The uniform result concerns the **linear** coefficient; it does not settle higher degrees for untested shapes or the general conjecture.

| Full glued shape | Cells | \(F(2)\) | Exact \(F'(0)\) |
|---|---:|---:|---:|
| Rectangle–rectangle–staircase seed \((5,3,5,2,4)\) | 38 | 10,208 | \(147571/8562829275\) |
| Rectangle grid minimum \((7,5,7,4,7)\) | 91 | 11,566,464 | \(10362706243/1537224456471228525\) |
| Bent strip \((E,N)=(4,3)\) | 86 | 887,891 | \(56963219153/554093421106024800\) |
| Bent strip \((32,32)\) | 200 | 2,197,157,152 | \(18609495192575111646612902549726027107/42269047332464716452537758682616593368603640603453173591523600\) |

For each row of the table, exact counts at \(t=0,\ldots,d\) determined the degree-\(d\) polynomial; the interpolation also matched at \(d+1\). I converted \(\sum_k\Delta^kF(0)\binom tk\) to monomials before checking signs. Independently contracting the joint middle-block table against both outer blocks gave \(F(2),F(3),F(4)=(10208,14832286,6215408112)\) for the seed and \((887891,76387829165,1408023620840385)\) for the starting strip.

**Trend.** All 2,000 rectangle derivatives were positive on \((c,a,w,b,v)\in[3,7]\times[2,5]\times[3,7]\times[1,4]\times[3,7]\). All 484 strip derivatives were positive on \(E,N\in\{1,\ldots,20,24,32\}\), using the 68-cell core \((13,12,11,9,8,7,6,5,4,3,2)/(7,3,2)\). Every one-coordinate increase between consecutive tested values strictly decreased the derivative. The small values at the grid corners are not evidence of an approaching sign change: the following bounds explain why.

**Uniform linear-term certificates.** Write \(z=1-s\) and \(\beta(i,j)=\int_0^1s^iz^j\,ds=i!j!/(i+j+1)!\). To obtain the integrals, encode cell \((i,j)\) by an east step leaving \(x=j-i\) at height \(i+\text{entry}\). Rows meeting the diagonal have a free start at \(x=1\) after deleting their first east step. Summing the nonintersecting-path determinants over ordered free starts gives a Pfaffian whose first sink row vanishes at \(t=0\). Thus only that row needs differentiating. The identity
\[
\frac{\log(1+u)+\log(1+v)}{u+v+uv}
=\int_0^1\frac{ds}{(1+su)(1+zv)}
\]
converts the derivatives of the resulting binomial sums into beta integrals.

For the **rectangles**, let \(m=a+b\), \(A=c+w+v-5\), with \(c,w,v\ge2\) and \(a,b\ge1\). The result is
\[
F'(0)=2^{c-2}\int_0^1 s^m z^A
 \bigl[s^{c-1}(3-2s)-(2s-1)R(s)\bigr]\,ds
 \ \ge\ 2^{c-2}\beta(m+c-1,A)>0.
\]
Explicitly, put \(U_{u,r}=\sum_{i=0}^{r}\binom{u-2+i}{i}z^i\), with an empty sum zero. The staircase free-start matrix is a reversed Pascal matrix, giving signed cofactors \((-1)^i2^{c-2-i}\) for \(0\le i<c-1\). The two rectangular blocks then give
\[
R=s^{c+w-3}z\,U_{w,a-2}
  +p z^a\bigl(s^{c+w-3}+s^Az\,U_{v,b-2}\bigr),
\qquad
p=\begin{cases}\binom{w+a-4}{a-2}&a\ge2,\\
\mathbf1_{w=2}&a=1.\end{cases}
\]
In particular \(0\le R\le s^{c-2}z\): extend the \(v\)-sum by its binomial series; for \(a\ge2\) the resulting second term fits in the omitted tail of the \(w\)-sum, and for \(a=1\) the bound is direct. When \(s\ge1/2\), use \(s(3-2s)-(2s-1)z=1\); below \(1/2\), the \(R\)-term already helps. As a separate check, direct order-ideal interpolation matched the derivative formula on 162 small shapes, with all 2,727 positive-degree coefficients positive.

For the **bent strip**, put \(m=N+5\), \(A=E+9\). The fixed core contributes a polynomial \(H=\sum_{i=7}^{13}h_i s^iz^{13-i}\), with
\[
(h_7,\ldots,h_{13})=(1,513,5321,2167,164,24,2).
\]
The two-cell prefix rows have the same signed multiplier \(-1392\); their geometric sum gives the full derivative
\[
F'(0)=\int_0^1 s^m z^A
 \left[H-1392(2s-1)s^{A-1}z^4(1-z^{N+1})\right]\,ds .
\]
Since \(A\ge10\), the bracket is at least \(H-1392s^9z^4\). This changes just one displayed coefficient, from \(5321\) to \(3929\). Keeping only the first positive term therefore gives **\(F'(0)\ge\beta(N+12,E+15)>0\)**. This rules out the proposed negative-derivative signal even for unbalanced or arbitrarily long strips.
