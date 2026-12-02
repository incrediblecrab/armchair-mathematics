**None of the three proposed tests gives a counterexample.** The useful literature construction is the **Gel'fand–Dikii differential-polynomial recursion**, applied through the Witten–Kontsevich KdV hierarchy. It lets one bound denominators by inspecting just the first ten flows, rather than interpolating a degree-68 polynomial or enumerating the partitions of 51.

| Test | Result |
|---|---|
| \((g,p)=(21,7)\) | All eight proposed integrals have denominator exponent at most **7**. Under the stated cyclic-orbit bound, all eight proposed residues are zero. |
| \((50,5)\) | The maximum denominator exponent in the proposed family is **25**. An exact witness is \(5^{25}A_{25}\equiv 2\pmod 5\). |
| \((18,13)\) | An admissible witness is \(13^3\langle\tau_6^3\tau_{37}\rangle_{18}\equiv 8\pmod {13}\). Together with the stated upper bound, this gives \(\nu_{13}(D_{18})=3\). |

The literature inputs here are the classical Gel'fand–Dikii recursion, Witten–Kontsevich, and the string and one-point equations. The bounds and residues below are deductions from those inputs, not claims that these particular computations appeared in those works. Liu–Xu's \(n\)-point recursion and the DVV Virasoro recursion are independent ways to check the first and third tests, respectively.

**Finite flow check.** Write \(u_j=\partial_x^j u\), \(s=\hbar^2\), and \(\partial_{t_d}u=K_d\). In the intersection-number normalization, the Gel'fand–Dikii resolvent satisfies
\[
 R^2=1+z\left(2uR^2+\tfrac{s}{2}RR''-\tfrac{s}{4}(R')^2\right),
 \qquad R(0)=1,\qquad K_d=\frac{[z^{d+1}]R'}{(2d+1)!!},
\]
where primes differentiate in \(x\). For a monomial \(c\,s^h\prod u_j^{e_j}\) of \(K_d\), put \(r=(p-1)/2\). The finite check needed is
\[
 \nu_p(c\,e_0!)\ \ge\ -\lfloor h/r\rfloor
 \quad\text{for }(p,d_{\max})=(7,9),(5,2),(13,6),\qquad 0\le d\le d_{\max}.
\]
Here is reproducible Sage code for that exact coefficient check. It sets \(s=1\) because the genus degree of each monomial is recovered as \(h=d+1-\sum e_j\).

```python
P = PolynomialRing(QQ, names=tuple("u%d" % j for j in range(20)))
u = P.gens()
def dx(f):
    return sum((u[j+1] * f.derivative(u[j]) for j in range(19)), P.zero())

R = [P.one()]
for n in range(1, 11):
    a = P.zero()
    for i in range(n):
        f, g = R[i], R[n-1-i]
        a += 2*u[0]*f*g + (QQ(1)/2)*f*dx(dx(g)) - (QQ(1)/4)*dx(f)*dx(g)
    R.append((QQ(1)/2)*(a - sum(R[i]*R[n-i] for i in range(1, n))))
    K = (QQ(1)/prod(2*j+1 for j in range(n))) * dx(R[n])
    for p, bound in [(7, 9), (5, 2), (13, 6)]:
        if n-1 <= bound:
            for e, c in K.dict().items():
                h = n - sum(e)
                assert (c*factorial(e[0])).valuation(p) >= -(h//((p-1)//2))
```

**Why this bounds descendants.** Treat one distinguished insertion \(\tau_L\) by linearizing in \(t_L\), and use the small flows for the other marks. The initial linear term at genus \(h\) is \(x^{L-3h}/(24^h h!(L-3h)!)\) when \(L\ge3h\), and zero otherwise. In exponential-generating coefficients in \(x\) and the small times, its valuation is at least \(-\lfloor h/r\rfloor\). This bound is preserved by products, differentiation, and the checked flows. The factor \(e_0!\) in the check matters: the background \(u\) has zero constant term in \(x\) and the times, so \(u^k/k!\) preserves exponential-generating integrality by counting unordered partitions of labeled inputs. Its linearization is \(u^{k-1}\delta u/(k-1)!\).

This first bounds descendants with two extra \(\tau_0\)'s. Apply string twice with distinguished insertion \(\tau_{L+2}\): the desired tuple with \(\tau_L\) occurs with coefficient one, and every other term has a strictly smaller sum of small-mark exponents. Induction therefore gives the same bound without the two \(\tau_0\)'s. This covers all eight genus-21 tuples and every proposed \(A_m\).

**Exact witnesses.** For \(p=5,13\), use only flows \(d\le r\). Their only coefficient with a \(p\)-denominator is the top term of \(K_r\),
\[
 c_r s^r u_{2r+1},\qquad c_r=\frac{1}{4^r(2r+1)!!}.
\]
Indeed, the finite check handles \(h<r\) since \(e_0! \) is then a \(p\)-unit, and the displayed linear term is the only term of genus degree \(r\). At \(g=rm\), with exactly \(m\) small marks, a pole of order \(m\) must use that term at **every** step: positive initial genus \(h\) costs only \(\nu_p(h!)<h/r\), and a lower flow cannot supply the pole. Thus all string-correction tuples, which have at least one lowered small mark, vanish after scaling and reducing modulo \(p\).

With all \(m\) small marks equal to \(r\), the surviving operation is simply \(\partial_x^{pm}\) on \(x^{pm}/(pm)!\). Hence the exact certificate is
\[
 p^m\langle\tau_r^m\tau_{pm-2}\rangle_{rm}
 \equiv (p c_r)^m\pmod p.
\]
Taking \((p,m)=(5,25)\) and \((13,3)\) gives the residues in the table. These tests are consistent with the conjecture; they do not establish it in general.
