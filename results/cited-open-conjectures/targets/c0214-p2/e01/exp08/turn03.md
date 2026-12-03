```python
from math import comb, factorial, gcd, lcm, prod
from fractions import Fraction
from functools import reduce

def test(p, q, direct):
    s = p + q
    h = s + 6
    D = 4*s + 10
    size = (p+4)*(q+4)-6
    left = [comb(i+p, p) for i in range(D+4)]
    right = [comb(i+q, q) for i in range(D+4)]

    def S(t):
        M = t+2
        a=b=c=d=e=f=s0=s1=s2=s3=0
        for x in range(M+1):
            w = left[M-x]*right[x]
            x2 = x*x
            a += w*(x*s0-s1)
            b += w*(x2*s0-s2)
            c += w*(x2*x*s0-s3)
            d += w*x*(x*s1-s2)
            e += w*x*(x2*s1-s3)
            f += w*x2*(x*s2-s3)
            s0 += w
            s1 += w*x
            s2 += w*x2
            s3 += w*x2*x
        return a*f-b*e+c*d

    def R(t):
        if t==0:
            return 0
        return (factorial(t+h)//factorial(t-1))*(factorial(t+h-2)//factorial(t+1))

    def evalpoly(P, x):
        y = 0
        for c in reversed(P):
            y = x*y+c
        return y

    nodes = [i*(i+h) for i in range(1,s+2)]
    base = [1]
    for v in nodes:
        base = [-v*base[0]]+[x-v*y for x,y in zip(base,base[1:])]+[base[-1]]
    vals = [S(t) for t in range(s+2)]
    w = [Fraction(vals[t], R(t)*prod(v-u for u in nodes if u!=v))
         for t,v in enumerate(nodes,1)]
    scale = lcm(*(c.denominator for c in w))
    A = [0]*(s+1)
    for v,c in zip(nodes,w):
        k = c.numerator*(scale//c.denominator)
        b = 1
        for j in range(s,-1,-1):
            A[j] += b*k
            b = b*v+base[j]
        assert b == 0

    # Both sides have degree at most D, independently of any proposed
    # reflection symmetry or conjectured multiplicities of negative roots.
    for t in range(D+1):
        actual = vals[t] if t<len(vals) else S(t)
        assert scale*actual == R(t)*evalpoly(A,t*(t+h)), (p,q,t)
    g = reduce(gcd,A)
    Q = [a//g for a in A]
    assert len(Q)==s+1 and min(Q)>0

    if direct:
        N = s+4
        cells = [(i,j) for i in range(1,p+5) for j in range(max(i,p+1),N+1)]
        assert len(cells)==size
        idx = {c:k for k,c in enumerate(cells)}
        ideals = [0]
        for k,(i,j) in enumerate(cells):
            req = sum(1<<idx[c] for c in [(i-1,j),(i,j-1)] if c in idx)
            ideals += [m|(1<<k) for m in ideals if (m&req)==req]
        lookup = {m:j for j,m in enumerate(ideals)}
        edges = [[(j,lookup[m^bit]) for j,m in enumerate(ideals)
                  if m&bit and (m^bit) in lookup] for bit in (1<<k for k in range(size))]
        counts = [int(m==0) for m in ideals]
        full = lookup[(1<<size)-1]
        factors = [i+j+2 for i in range(1,p+1) for j in range(1,q+1)]
        def raw(t):
            return prod(t+k for k in factors)*R(t)*evalpoly(Q,t*(t+h))
        norm = raw(1)
        for t in range(size+1):
            assert norm*counts[full] == raw(t), (p,q,t)
            if t<size:
                for layer in edges:
                    for hi,lo in layer:
                        counts[hi] += counts[lo]
        print("direct from cells:",p,q,"ideals",len(ideals),"all t=0..",size,flush=True)

    linear = (Fraction(2*Q[0],(h-1)*(h+1)*evalpoly(Q,h+1)) *
              Fraction(factorial(p+3)*factorial(q+3),6*factorial(s+3)))
    print("p,q",p,q,"shape degree",size,"Weyl identity points",D+1,
          "positive Q coefficients",len(Q),"exact linear",linear,flush=True)

for p,q in [(1,2),(2,3),(3,4),(4,7),(1,200),(199,200)]:
    test(p,q,q<=7)
```
