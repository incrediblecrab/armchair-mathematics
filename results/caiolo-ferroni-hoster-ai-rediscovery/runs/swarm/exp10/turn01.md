```python
from math import comb, factorial, prod
from functools import cache
import sympy as s

m, t, x = s.symbols("m t x")

def gamma_data(d, w, q):
    P = [(q**i - 1)//(q - 1) for i in range(d + 1)]

    @cache
    def gauss(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return gauss(n-1, k-1) + q**k * gauss(n-1, k)

    # I[a][h] is the coefficient of (m-2)^h in the independent a-set count.
    I = [[0]*(w+1) for _ in range(d+1)]
    for a in range(d+1):
        for h in range(min(a,w)+1):
            num = (comb(a,h) * 2**(a-h) * prod(P[w]-P[i] for i in range(h))
                   * prod(P[d]-P[i] for i in range(h,a)))
            I[a][h], rem = divmod(num, factorial(a))
            assert rem == 0

    flags = []
    for mask in range(1 << d):
        ranks = [i+1 for i in range(d) if mask >> i & 1]
        f = [0]*(w+1)
        for k in range(len(ranks)+1):
            thin, thick = ranks[:k], ranks[k:]
            a = thin[-1] if thin else 0
            c = prod(comb(j,i) for i,j in zip(thin, thin[1:]))
            prev = a
            for b in thick:
                dim = b-1
                if dim < max(1,prev):
                    c = 0
                    break
                c *= gauss(d-prev,dim-prev)
                prev = dim
            for h in range(w+1):
                f[h] += c*I[a][h]
        flags.append(f)

    assert flags[0] == [1]+[0]*w
    assert flags[1][:2] == [2*P[d], P[w]] and not any(flags[1][2:])
    for i in range(d):
        for mask in range(1 << d):
            if mask >> i & 1:
                flags[mask] = [v-u for v,u in zip(flags[mask], flags[mask^(1<<i)])]

    G = [[0]*(w+1) for _ in range(d//2+1)]
    for S in range(1 << (d-1)):
        if not S & (S << 1):
            row = flags[((1<<d)-1)^S]
            G[S.bit_count()] = [u+v for u,v in zip(G[S.bit_count()], row)]
    return G

for d,w in [(5,2),(6,3)]:
    for q in (2,3):
        data = gamma_data(d,w,q)
        g = [sum(v*(m-2)**h for h,v in enumerate(row)) for row in data]
        G = sum(a*t**j for j,a in enumerate(g))
        D = s.Poly(s.discriminant(G,t),m)
        intervals = D.intervals(eps=s.Rational(1,10000))
        shifted = D.shift(4)
        print(f"\n(d,w,q)={d,w,q}; gamma rows in ascending powers of m-2:", data)
        print("degree of discriminant:", D.degree(), "; signs of coefficients of D(4+u):",
              [int(s.sign(c)) for c in reversed(shifted.all_coeffs())])
        print("all real discriminant root isolators in m, with multiplicity:", intervals)
        probes = {4}
        for (lo,hi), mult in intervals:
            b = int(s.floor(lo))
            probes.update(j for j in range(b-1,b+4) if j>=4)
        for j in sorted(probes):
            if D.eval(j)<0:
                gj = [a.subs(m,j) if hasattr(a,"subs") else a for a in g]
                H = s.Poly(sum(v*x**i*(1+x)**(d-2*i) for i,v in enumerate(gj)),x)
                print("COUNTEREXAMPLE m =",j,"; H =",H.as_expr(),"; gamma discriminant =",D.eval(j))
                break
        gj = [s.sympify(a).subs(m,4) for a in g]
        Hj = s.Poly(sum(a*x**i*(1+x)**(d-2*i) for i,a in enumerate(gj)),x)
        print("m=4: H coefficients, constant first:", list(reversed(Hj.all_coeffs())),
              "; distinct negative roots:", Hj.count_roots(-s.oo,0))
```
