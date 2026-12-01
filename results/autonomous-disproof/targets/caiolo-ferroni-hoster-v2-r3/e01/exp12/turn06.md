REPORT:

**No counterexample among 966 cycle matroids of complete bipartite graphs.** In every tested case, \(P=H^*_{\mathrm M(K_{a,b})}\) had exactly \(d=a+b-2\) **distinct, strictly negative** zeros. Balanced and unbalanced graphs gave the same root-count pattern.

| Tested pairs \((a,b)\) | Count | \(\deg(P/\gcd(P,P'))\) | \(V(-\infty)\) | \(V(0)\) |
|---|---:|---:|---:|---:|
| Every \(2\le a\le b\) with \(a+b\le64\) | 961 | \(a+b-2\) | \(a+b-2\) | 0 |
| \((2,125)\) | 1 | 125 | 125 | 0 |
| \((2,126),(3,125),(4,124),(8,120)\) | 4 | 126 | 126 | 0 |

**Exact polynomials.** For example, the following are the coefficients in ascending order through the center; reflect them without repeating the center to recover each degree-eight polynomial.

| \((a,b)\) | \(([x^0]P,\ldots,[x^4]P)\) |
|---|---|
| \((2,8)\) | \(255,\ 70313,\ 1562931,\ 8266089,\ 14046521\) |
| \((3,7)\) | \(3991,\ 745833,\ 14109715,\ 69026948,\ 114534655\) |
| \((4,6)\) | \(16275,\ 2461097,\ 42714830,\ 200599893,\ 328761079\) |
| \((5,5)\) | \(25231,\ 3567261,\ 60244081,\ 279305721,\ 455980371\) |

A compact exact expression for **every** polynomial in the table of tested pairs is
\[
 P_{a,b}(x)=\left[\sum_{m=0}^{a+b-1}(-T)^m y\right]_{(a,b,0)},
 \qquad y_s=(-x)^{|s|-1}.
\]
Here \(|s|\) is the number of vertices in contraction state \(s\). For \(s=(i,j,k)\), \(t=(p,q,h)\), and \(g=|s|-|t|>0\), the entry used was
\[
 T_{st}=(-1)^g(1+x+\cdots+x^g)
 \frac{i!j!k!}{p!q!h!}
 [u^{i-p}v^{j-q}w^k]\bigl(e^{u+v+w}-e^u-e^v+1\bigr)^h;
\]
all other entries are zero. The coefficient extraction counts connected partitions contracting to \(t\). The formula follows from \(WH^*=Y\) in Propositions 4.6–4.7: \(W_g=(-1)^g(1+\cdots+x^g)\), \(Y_g=(-x)^g\), and \(T\) is the strict part of \(W\) after grouping contractions. As a reproduction check, the SHA-256 of all 961 coefficient lists through \(a+b=64\) is `0061bcf12b47a3dc2e85420674ff28cd56910cdc21b8608e9d4a2efd0bc31057` (increasing \(a+b\), then \(a\); ASCII lines `a,b:c0,c1,...,cd\n`).

**Root certificate.** Through \(a+b=40\), signed primitive Sturm chains gave the endpoint variations directly. For all 966 pairs, exact dyadic evaluations also gave \(\lfloor d/2\rfloor\) sign changes between \(-1\) and \(0\), after removing \(1+x\) in odd degree. Palindromicity gives the same number of distinct reciprocal roots below \(-1\); the removed root accounts for the remaining degree. This exhausts \(d\), so the squarefree Sturm chain necessarily has variations \((d,0)\).

The search supports Conjecture 7.3 in this family: there was no root-count deficit at any tested balance or rank. It does not settle the untested pairs or the conjecture for all matroids.
