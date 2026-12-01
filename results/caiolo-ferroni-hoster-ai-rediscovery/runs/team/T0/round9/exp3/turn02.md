REPORT:

**H3 is excluded.** For both the Fano pencil and the triangle, every integer \(a\ge3\) and every \(b\in\{1,2,3,5\}\) gives a dual Chow polynomial with **six distinct negative zeros**. This supports Conjecture 7.3 but does not prove it.

I computed the gamma cubic \(G\) by matching rank and binomially weighted flag counts. Its coefficients have degree at most six in \(a\): before a flag takes a distinguished block whole, it names at most two labels from that block. Exact interpolation at \(a=3,\ldots,9\) agreed with a separate evaluation at \(a=10\) in all eight families.

**Exact root certificate.** Write \(G(t)=\sum_k\binom{a-3}{k}R_k(t)\). Across all 52 nonzero Newton rows \(R_k\), the endpoint signs were respectively \((-,+),(+,-),(-,+)\) on
\[
(-4,-2),\qquad (-1/4,-1/8),\qquad (-1/32,-1/128).
\]
The binomial weights are nonnegative and the zeroth row always has weight one. Thus \(G\) has one root in each interval. Each gives two distinct negative reciprocal zeros of \(H^*(x)=(1+x)^6G(x/(1+x)^2)\). Exact Sturm counts also found no discriminant zero or cubic degree drop anywhere on the real parameter ray \(a\ge3\).

**The Hall constraint changes growth, not the limiting roots.** At \((a,b)=(3,1)\), the ascending gamma vectors are \((873,65659,307880,91152)\) for the pencil and \((816,61187,286544,84769)\) for the triangle. The three distinguished blocks have joint ranks seven and six, respectively. For fixed \(b\), the pencil’s leading term in \(a\) is \(a^6L(t)/8\), while the triangle’s is \(9ba^5L(t)/4\), with the **same** \(L(t)=1+57t+230t^2+61t^3\). The triangle loses an entire parameter degree without bringing any two roots into the same interval.
