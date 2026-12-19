REPORT:

**The proposed twelve-weight family is ruled out.** For every even \(n>8192\) and every admissible triple \((a,b,c)\), its profile has deficit \(0\) or \(2\), never \(4\). This supports Conjecture 1.1 within the tested family; it does not settle the conjecture for other profiles.

The direct ratio search through span \(c-a=1024\) found that of **65,096,050** triples passing the first-ratio limit, only **343** had overlapping integer brackets for the two equations. None had an integer solution in the overlap. A divisibility bound then excluded **all spans**, without an upper bound on \(n\).

Here is the exclusion certificate. Write \(s=c-a\), \(M=m+1\), \(A=t_b-t_a\), \(B=t_c-t_b\), and \(W=A+B\). Reflection kills the odd centered moments. By Lemma 3.1, deficit at least four therefore requires the zeroth and second moments both to vanish, giving
\[
D_b=D_a+D_c,\qquad t_bD_b=t_aD_a+t_cD_c.
\]
Thus \(D_c/D_a=A/B\). Expanding this ratio gives
\[
\frac{V}{U}:=\frac{\binom{M+c}{s}}{\binom{M-a-1}{s}}
=\frac{(2c+1)B}{(2a+1)A}.
\]
Consequently \(V\le K\,\mathrm{lcm}(1,\ldots,2c)\), where \(K=(2c+1)W\). Indeed, for each prime \(p\), at most one of the two numerator blocks of length \(s\) contains a multiple of the first power of \(p\) exceeding \(2c\): their combined diameter is \(2c\). Each lower power contributes at most one to either binomial valuation after division by \(s!\). Hence \(\gcd(U,V)\mid\mathrm{lcm}(1,\ldots,2c)\).

The first-ratio cutoff gives \(2c+1<5s\). Summing \(\log((M+u)/(M-u))>2u/M\) over \(a<u\le c\) gives \(M>W/\ln K\); summing over \(a<u\le b\) and using \(D_b>D_a\) gives \(M>2a^2\).

- **Finite spans:** For every even \(6\le s<131072\) and \(1\le a<3s/2\), put \(c=a+s\) and \(M_0=\max(4098,\,2a^2+1,\,\lfloor W/\operatorname{bitlength}(K)\rfloor+1)\). Exact integer bounds certified \(\binom{M_0+c}{s}>K\,\mathrm{lcm}(1,\ldots,2c)\) for all **6,442,287,098** pairs. The computation covered them in 184 rectangles using power bounds and 66 using exact binomial/lcm comparisons. Since \(M\ge M_0\), none can work.
- **Remaining spans:** For \(s\ge131072\), \(K<(5s)^3<2^{s/2048}\), so \(M>W/\ln K>2048s\). This forces \(V>(M/s)^s>2048^s\), whereas the necessary upper bound gives \(V\le K4^{2c}<2^s4^{5s}=2048^s\). This contradiction excludes the entire tail.
