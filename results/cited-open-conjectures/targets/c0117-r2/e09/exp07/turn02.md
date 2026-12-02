REPORT:
**No counterexample: all 45 selected coefficients had \(A>B\).** For every \(t=24,\ldots,32\), the first gap at which the unreflected splits carried at least half the weight was \(g^*=t+1\). At each fixed \(t\), the relative margin \((A-B)/B\) increased strictly across the five tested gaps \(g=t-1,\ldots,t+3\). Crossing the majority threshold strengthened the inequality rather than reversing it.

The smallest relative margin occurred at \(t=32,\ g=31\), or \((m,n,d)=(1024,1055,2014)\). Its exact integer bound was
\[
1{,}872{,}306\,B\ \le\ 10^9(A-B)\ <\ 1{,}872{,}307\,B.
\]
At the threshold itself, \(\lfloor10^9(A-B)/B\rfloor\) decreased with \(t\), from \(3{,}550{,}888\) at \(t=24\) to \(1{,}985{,}618\) at \(t=32\).

For reconstruction, the full coefficients used the exact RSK hook-square sum in its binomial form, valid here since \(s\ge2j\):
\[
b_j(s)=P_{s,s-j}=\sum_{k=0}^{j}(-1)^{j-k}k!\binom{s}{k}^{2}\binom{2s-2k-1}{j-k}.
\]
With \(C_r(u,v)=\sum_{b=0}^{r}b_{r-b}(u)b_b(v)\), the comparison was \(A=C_r(m-1,n+1)\) against \(B=C_r(m,n)\); no split was discarded. This rules out the proposed counterexample family over the specified range, not a counterexample to Conjecture 1.3 elsewhere.
