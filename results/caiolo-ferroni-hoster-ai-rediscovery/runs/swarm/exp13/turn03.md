```python
from math import comb, factorial
from time import monotonic

start = monotonic()

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return out

# Z(c)_{FG}=c^rk(G/F). Put Q=Z(-1)^(-1) Z(-x).
# Props. 4.6-4.7 give H=(1-x) sum_{k>=1} x^(k-1) Q^k.
# A fixed entry of Q^k is polynomial in k of degree at most the rank.
def value(a,b,x):
    if x == 0:
        return 2**a*3**b-2**b
    n = a+2*b
    r, t = n+1, 1-x
    p = [j*t for j in range(r+4)]
    q = [(3*v*v+(1+x)*v)//2 for v in p]
    pa = [v**a for v in p]
    f = []
    for k in range(1,r+3):
        pk = p[k]
        s = 0
        for j in range(k):
            l = pk-p[j]
            s += (pk+x+l)**a * (q[j]+3*l*(pk+x)+x*x)**b
            if j:
                s -= pa[j]*(q[j]+3*l*p[j])**b
        f.append(t*s-pa[k]*q[k]**b)
    delta = differences(f)
    assert delta.pop() == 0
    # (1-x) sum_{k>=1} x^(k-1) binom(k-1,j) = (x/t)^j.
    v, den = delta[-1], 1
    for c in delta[-2::-1]:
        den *= t
        v = v*x+c*den
    h, rem = divmod(v,den)
    assert rem == 0
    return h

def polynomial(a,b):
    n = a+2*b
    values = []
    for i in range(n+1):
        if monotonic()-start > 268:
            print("time limit before finishing", (a,b), "at node", i, flush=True)
            raise SystemExit
        values.append(value(a,b,-i))
    ds = differences(values)
    cs = []
    for i,c in enumerate(ds):
        v,rem = divmod(c,factorial(i))
        assert not rem
        cs.append(v)
    p = [cs[-1]]
    for j in range(n-1,-1,-1):
        p = [cs[j]-j*p[0], *(-u-j*v for u,v in zip(p,p[1:])), -p[-1]]
    assert p==p[::-1] and min(p)>0 and p[0]==2**a*3**b-2**b
    g = []
    for k in range(n//2+1):
        g.append(p[k]-sum(c*comb(n-2*j,k-j) for j,c in enumerate(g)))
    assert min(g)>0
    return p,g

def sgn(g,m,e):
    y = g[-1]
    if e>=0:
        u = -(m<<e)
        for c in g[-2::-1]:
            y = y*u+c
    else:
        for i,c in enumerate(g[-2::-1],1):
            y = -m*y+(c<<(-e*i))
    return (y>0)-(y<0)

def bins(g,n):
    d = len(g)-1
    for k in (2,3,4,5,6):
        w = 1<<k
        runs = []
        for e in range(2*n.bit_length()+3,-n-18,-1):
            for m in range(2*w-1,w-1,-1):
                s = sgn(g,m,e-k)
                if s:
                    if not runs or runs[-1][0]!=s:
                        runs.append((s,[]))
                    runs[-1][1].append((m,e-k))
        if len(runs)==d+1:
            return [pts[len(pts)//2] for s,pts in runs[1:-1]]
    return None

shared = {}
for a,b in [(3,3),(28,46),(40,40),(2,59),(118,1),
            (60,60),(34,73),(80,80),(40,100),(100,100),(46,127)]:
    n = a+2*b
    p,g = polynomial(a,b)
    if (a,b)==(3,3):
        assert g==[208,118339,3513702,15770148,10064628]
    pts = shared.get(n)
    d = len(g)-1
    reuse = pts is not None and all(sgn(g,m,e)==(-1)**(d-i)
                                    for i,(m,e) in enumerate(pts,1))
    if not reuse:
        pts = bins(g,n)
        if pts is None:
            import sympy as sp
            z = sp.Symbol("z")
            f = sp.Poly.from_list(g[::-1],z)
            facts = f.sqf_list()[1]
            count = sum(m*h.count_roots(-sp.oo,0) for h,m in facts)
            print("fallback",a,b,"count",count,"degree",d,flush=True)
            if count!=d:
                print("COUNTEREXAMPLE",a,b,"H ascending",p,"gamma ascending",g,flush=True)
                break
        else:
            shared.setdefault(n,pts)
    print("verified",(a,b),"degree H",n,"simple negative gamma roots" if pts else "negative gamma roots",d,
          "reused fixed-rank separators",reuse,"gamma[0]",g[0],
          "seconds",round(monotonic()-start,1),flush=True)
```
