Statement (Richard Stanley, comment of December 21, 2014 on MathOverflow question 190646 by Igor Makhlin, quoted from the text returned by the Stack Exchange API):

> Some random checking suggests that an even stronger statement is true: under your condition on $\lambda$, the expansion of $P_\lambda(x;-t)$ in terms of Schur functions has coefficients that are polynomials in $t$ with nonnegative coefficients.

The condition and the polynomial, from Makhlin's question (current revision 4):

> Consider a sequence of nonnegative integers $\lambda=(\lambda_1,\ldots,\lambda_n)$ with $\lambda_i\ge \lambda_{i+1}+2$ (the weight $\lambda-2\rho$ is dominant, in terms of $\mathfrak{gl}_n$ weights). Next, consider the polynomial $$P_\lambda(x_1,\ldots,x_n;t)=\sum\limits_{\sigma\in S_n} \sigma\left(x_1^{\lambda_1}\ldots x_n^{\lambda_n}\prod\limits_{i<j}\dfrac{x_i-tx_j}{x_i-x_j}\right).$$ [...] I'm just trying to accentuate the fact that I'm concerned with this specific polynomial, not an element of $\Lambda_{\mathbb{C}[t]}$.

Stanley's comment of December 23, 2014:

> I found a simple proof that if $\lambda=(\lambda_1,\dots,\lambda_n)$, where $\lambda_i\geq \lambda_{i+1}+n-1$ for all $1\leq i\leq n-1$, then the coefficients of the Schur function expansion of $P_\lambda(x_1,\dots,x_n;t)$ are polynomials in $t$ with nonnegative coefficients (which can be described combinatorially). I don't see any way of extending the proof to answer Igor's question.

Definitions and conventions: $\sigma\in S_n$ permutes $x_1,\ldots,x_n$; the polynomial has exactly $n$ variables, $n$ being the length of $\lambda$, whose entries are nonnegative integers (a last entry $0$ is allowed). Schur functions are the Schur polynomials $s_\mu(x_1,\ldots,x_n)$ for partitions $\mu$ with at most $n$ parts.

Added by a person after reading the original (the question, its four revisions, all 12 comments and both answers, fetched again through the Stack Exchange API on December 3, 2026; dates in UTC), restricting the statement to the case our own result leaves open:

Stanley's statement is false in six variables: for $n = 6$ and $\lambda = (10,8,6,4,2,0)$ the coefficient of $s_{(6,6,6,4,4,4)}$ in $P_\lambda(x_1,\ldots,x_6;-t)$ is $t^8+2t^9+3t^{10}-t^{11}$ (a verified result of ours). This target is the statement restricted to $n = 4$ and $n = 5$ variables. For $n \le 3$ the gap condition $\lambda_i \ge \lambda_{i+1}+2$ already gives Stanley's December 23 hypothesis $\lambda_i \ge \lambda_{i+1}+n-1$ (his comment writes $t$, but the question is about $-t$; for $-t$, write $\Delta\cdot P_\lambda(x;-t)$ as the alternant of $x^\lambda\prod_{i<j}(x_i+tx_j)$: with gaps at least $n-1$ every exponent vector in that product is weakly decreasing, so each term either vanishes under alternation or contributes $+t^k s_\mu$). An earlier search of ours found no failure for $n = 4$ with $\lambda_1 \le 11$ or for $n = 5$ with $\lambda_1 \le 10$; that is small-range evidence only. A counterexample is $n \in \{4, 5\}$, a sequence $\lambda$ of $n$ nonnegative integers with $\lambda_i \ge \lambda_{i+1}+2$ for all $i < n$, a partition $\mu$ with at most $n$ parts, and an integer $k$, such that the coefficient of $t^k s_\mu$ in $P_\lambda(x_1,\ldots,x_n;-t)$ is negative. The polynomial must have exactly $n$ variables.
