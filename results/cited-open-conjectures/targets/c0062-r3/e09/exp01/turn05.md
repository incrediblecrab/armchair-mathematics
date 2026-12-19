REPORT:

**No counterexample in the requested scan.** For \(\lambda=(3^a)\), \(\mu=(2^b,1^{3a-2b})\), I checked every \(5\le a\le20\), \(0\le b\le\lfloor3a/2\rfloor\), and distinct \(k\in\{2,3,4,a-1,a,a+1\}\). All **1,864** normalized transition polynomials divided exactly in \(\mathbb Z[t]\). Of the **1,930,760** coefficients from degree zero through the respective top degrees, **1,497,900 were positive and 432,860 were zero**.

Writing \(n=3a\), every polynomial had contiguous support exactly on
\[
\left[k\max(n-2b,b),\quad nk+\binom{n-b}{2}+\binom b2\right],
\]
with coefficient **1 at both endpoints**. For example, \(\lambda=(3^5)\), \(\mu=(2^6,1^3)\), \(k=5\) gave support \([30,126]\) and \([t^{78}]C_5=9{,}293{,}455{,}744\).

To reproduce the numerator, set \(p=n-b\). For \(b\le i\le p\), \(0\le j\le b\), \(j\le u\le i\), q-Whittaker branching contributes the monomial \(x_1^u x_2^{i+j-u}x_3^{n-i-j}\) with weight
\[
{p-b\brack i-b}_t\,{b\brack j}_t\,{i-j\brack u-j}_t.
\]
I summed these terms against \((x_1x_2x_3)^{-a}\Delta\), applied the rectangle hook product, and checked exact division by \(\operatorname{CT}\Delta\) before inspecting the coefficients. Every \(b=0\) control equaled \(t^{nk}[n]_t!\). For \(1\le a\le4\), \(1\le k\le10\), all **180** additional polynomials were nonnegative, and their evaluations at \(t=2\) matched independent vertical-Pieri inversion.

This rules out the tested range as a source of counterexamples and favors Conjecture 1.5 there; it does not prove positivity for untested \(a,k\) or other shapes.
