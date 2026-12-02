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
    # 2^d d! H((z-1)/2): shift each binomial basis term by one
    # using one exact linear division and one linear multiplication.
    def mul(p,c):
        return [v+c*w for v,w in zip([0]+p,p+[0])]
    p = [1]
    for r in range(1,d+1):
        p = mul(p,2*r-1)
    Q = [0]*(d+1)
    for k,c in enumerate(h):
        Q = [v+c*w for v,w in zip(Q,p)]
        if k < d:
            u = 2*(d-k)-1
            q = [0]*d
            q[-1] = p[-1]
            for r in range(d-1,0,-1):
                q[r-1] = p[r]-u*q[r]
            assert p[0] == u*q[0]
            p = mul(q,-2*k-1)
    assert not any(Q[1-d%2::2])
    return S.Poly.from_list([(-1)**j*Q[d-2*j] for j in range(d//2+1)],
                            y,domain=S.ZZ).primitive()[1],h

def direct_counts(a,b):
    # Drop the singleton coordinate. The generators are signed unit vectors
    # and signed A-to-B differences. With positive/negative masses P,N,
    # the gauge is max(P_A,N_B)+max(N_A,P_B): match opposite units across
    # the parts, and send any excess to the singleton.
    d = a+b
    def supports(v):
        return [(p,q,comb(v,p)*comb(v-p,q))
                for p in range(v+1) for q in range(v-p+1)]
    out = [0]*(d+1)
    for i,j,ma in supports(a):
        for k,l,mb in supports(b):
            # For fixed supports, binom(r,i)binom(r,l) counts choices
            # with max(P_A,N_B)<=r. Difference it to count exact mass.
            first = [comb(r,i)*comb(r,l) for r in range(d+1)]
            second = [comb(r,j)*comb(r,k) for r in range(d+1)]
            for r,c in enumerate(first):
                w = ma*mb*(c-(first[r-1] if r else 0))
                if w:
                    for s in range(r,d+1):
                        out[s] += w*second[s-r]
    return out

for a,b in [(5,5),(4,5)]:
    _,h = make(a,b)
    d = a+b
    counts = direct_counts(a,b)
    assert counts == [sum(c*comb(s+d-k,d) for k,c in enumerate(h)) for s in range(d+1)]
    print("independent lattice counts s=0..d", (a,b,1), counts, flush=True)

def sturm(f):
    seq = [f,f.diff()]
    while seq[-1].degree() > 0:
        u,v = seq[-2:]
        r = u.prem(v)
        assert not r.is_zero
        if v.LC()>0 or (u.degree()-v.degree()+1)%2==0:
            r = -r
        seq.append(r.primitive()[1])
    def var(s):
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (var([int(q.terms()[-1][1])>0 for q in seq]),
            var([int(q.LC())>0 for q in seq]))

def count(P,e):
    z,evidence = e,[]
    for f,m in P.sqf_list()[1]:
        if not f.TC():
            f = f.exquo(S.Poly(y,y,domain=S.ZZ))
            z += 2*m
        if f.degree():
            v,w = sturm(f)
            evidence.append((f.degree(),m,v,w))
    return z+sum(2*m*(v-w) for _,m,v,w in evidence),z,evidence

start = monotonic()
for n in list(range(31,65)) + [72,80,96]:
    A,ha = make(n,n)
    B,hb = make(n-1,n)
    ca,za,sa = count(A,0)
    cb,zb,sb = count(B,1)
    if (ca,cb) != (2*n,2*n-1):
        print("OFF LINE",n,"counts",ca,cb,"Sturm",sa,sb,"h*",ha,hb,flush=True)
        break
    roots = S.intervals([A.as_expr(),B.as_expr()],inf=0,strict=True)
    pos = [(iv,(m.get(0,0),m.get(1,0))) for iv,m in roots if iv!=(0,0)]
    labels = [m for iv,m in pos]
    groups = labels[::-1]+[(za,zb)]+labels
    t,s = ([i for i,g in enumerate(groups) for _ in range(g[j])] for j in (0,1))
    assert (len(t),len(s)) == (ca,cb)
    bad = [i+1 for i in range(cb) if not t[i]<=s[i]<=t[i+1]]
    strict = all(t[i]<s[i]<t[i+1] for i in range(cb))
    print("n",n,"Sturm",sa,sb,"strict",strict,flush=True)
    if bad:
        print("ORDER FAILURE",bad,"positive y isolators",pos,"origin",(za,zb),
              "h*",ha,hb,flush=True)
        break
    if monotonic()-start > 210:
        break
```
