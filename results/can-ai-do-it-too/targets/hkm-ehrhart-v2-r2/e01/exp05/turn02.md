```python
from math import comb
from time import monotonic
import sympy as S

y = S.symbols("y")

def make(a, b):
    d = a+b
    h = [0]*(d+1)
    for j in range(min(a,b)+1):
        g = comb(a,j)*comb(b,j)*comb(2*j,j)
        for u in range(d-2*j+1):
            h[j+u] += g*comb(d-2*j,u)
    assert h == h[::-1] and h[1]+d+1 == 1+2*(a*b+a+b)
    # Q(z) = 2^d d! H((z-1)/2).
    Q = [0]*(d+1)
    for k, c in enumerate(h):
        p = [1]
        for r in range(1,d+1):
            v = 2*(r-k)-1
            p = [u+v*w for u,w in zip([0]+p,p+[0])]
        Q = [u+c*w for u,w in zip(Q,p)]
    e = d%2
    assert all(v == 0 for v in Q[1-e::2])
    # The rotated polynomial is proportional to x^e P(x^2).
    P = S.Poly.from_list([(-1)**j*Q[d-2*j] for j in range(d//2+1)],
                         y, domain=S.ZZ).primitive()[1]
    return P,h

def positive_sturm(f):
    seq = [f, f.diff()]
    while seq[-1].degree() > 0:
        a,b = seq[-2:]
        r = a.prem(b)
        assert not r.is_zero
        power = a.degree()-b.degree()+1
        if b.LC() > 0 or power%2 == 0:
            r = -r
        seq.append(r.primitive()[1])
    def variations(vals):
        return sum((u>0) != (v>0) for u,v in zip(vals,vals[1:]))
    return (variations([int(q.terms()[-1][1]) for q in seq]),
            variations([int(q.LC()) for q in seq]))

def count(P,e):
    zero, total, cert = e,e,[]
    for f,m in P.sqf_list()[1]:
        if f.TC() == 0:
            f = f.exquo(S.Poly(y,y,domain=S.ZZ))
            zero += 2*m
            total += 2*m
        if f.degree():
            v,w = positive_sturm(f)
            total += 2*m*(v-w)
            cert.append((f.degree(),m,v,w))
    return total,zero,cert

start = monotonic()
for n in range(5,31):
    A,ha = make(n,n)
    B,hb = make(n-1,n)
    a,za,ac = count(A,0)
    b,zb,bc = count(B,1)
    print("n",n,"real counts",(a,b),"Sturm (deg,m,V0+,Vinf)",ac,bc,flush=True)
    if (a,b) != (2*n,2*n-1):
        print("OFF LINE; h* ascending:",ha,hb)
        print("primitive A,B descending:",A.all_coeffs(),B.all_coeffs())
        break
    roots = S.intervals([A.as_expr(),B.as_expr()],inf=0,strict=True)
    pos = [(iv,(m.get(0,0),m.get(1,0))) for iv,m in roots if iv != (0,0)]
    labels = [m for iv,m in pos]
    groups = labels[::-1]+[(za,zb)]+labels
    t,s = ([i for i,g in enumerate(groups) for _ in range(g[j])] for j in (0,1))
    assert (len(t),len(s)) == (a,b)
    bad = [i+1 for i in range(b) if not t[i] <= s[i] <= t[i+1]]
    strict = all(t[i] < s[i] < t[i+1] for i in range(b))
    print("  strict",strict,"weak-order failures",bad,flush=True)
    if n == 5 or bad:
        print("  positive y isolators (interval,(A,B) multiplicities):",pos,
              "origin:",(za,zb),flush=True)
    if bad:
        print("ORDER FAILURE; h* ascending:",ha,hb)
        print("primitive A,B descending:",A.all_coeffs(),B.all_coeffs())
        break
    if monotonic()-start > 180:
        break
```
