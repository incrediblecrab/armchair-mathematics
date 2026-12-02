```python
from functools import cache
from math import comb
import sympy as S

# Rows independently recovered from the V8 flats in turn 1.
W = [(1,), (1,1), (1,2,1), (1,3,3,1), (3,8,6,0,1), (30,100,110,36,5,1)]
rk = (0,1,2,3,3,4)
z = S.Symbol("z")

@cache
def gamma(q):
    G = [[1]]
    for i in range(1,10):
        p = G[-1]
        G.append([1]+[p[a-1]+q**a*p[a] for a in range(1,i)]+[1])
    P = {}
    for i in range(10):
        for t, row in enumerate(W):
            h = [0]*max(1,i+rk[t])
            h[0] = q**comb(i,2)*row[0]
            for a in range(i+1):
                m = G[i][a]*q**comb(i-a,2)
                for s,w in enumerate(row):
                    d = i-a+rk[t]-rk[s]
                    if not w or d < 2:
                        continue
                    for j,c in enumerate(P[a,s]):
                        v = m*w*c
                        for b in range(1,d):
                            h[j+b] += v
            assert h == h[::-1]
            P[i,t] = h
    h = P[9,5][:]
    g = []
    for k in range(7):
        c = h[k]
        g.append(c)
        for j in range(13-2*k):
            h[k+j] -= c*comb(12-2*k,j)
    assert not any(h) and g[0] == 30*q**36
    return tuple(g)

def poly(g):
    return S.Poly.from_list(list(reversed(g)),z,domain=S.ZZ)

def sturm(g):
    f = poly(g).sqf_part()
    chain = [f,f.diff()]
    while chain[-1].degree() > 0:
        b = chain[-1]
        r = -chain[-2].prem(b if b.LC() > 0 else -b)
        assert not r.is_zero
        chain.append(r.primitive()[1])
    endpoints = [[p.LC()*(-1)**p.degree() for p in chain],
                 [p.TC() for p in chain], [p.LC() for p in chain]]
    signs = [[int(S.sign(c)) for c in seq if c] for seq in endpoints]
    return (f.degree(), [sum(a!=b for a,b in zip(s,s[1:])) for s in signs], signs)

def interpolate(values):
    # Recover a polynomial in Z[y] from values at y=0,1,...,D.
    dif = list(values)
    newton = []
    fact = 1
    while dif:
        k = len(newton)
        fact *= max(k,1)
        v,r = divmod(dif[0],fact)
        assert not r
        newton.append(v)
        dif = [b-a for a,b in zip(dif,dif[1:])]
        if not any(dif):
            break
    p = [newton[-1]]
    for k in reversed(range(len(newton)-1)):
        p = [newton[k]-k*p[0]]+[p[j-1]-k*p[j] for j in range(1,len(p))]+[p[-1]]
    return p

def ev(p,y):
    v = 0
    for c in reversed(p):
        v = v*y+c
    return v

def det(A):
    A = [r[:] for r in A]
    n,sign,prev = len(A),1,1
    for j in range(n-1):
        if not A[j][j]:
            k = next((k for k in range(j+1,n) if A[k][j]),None)
            if k is None:
                return 0
            A[k],A[j] = A[j],A[k]
            sign = -sign
        pivot = A[j][j]
        for i in range(j+1,n):
            a = A[i][j]
            for k in range(j+1,n):
                A[i][k],rem = divmod(pivot*A[i][k]-a*A[j][k],prev)
                assert not rem
        prev = pivot
    return sign*A[-1][-1]

def signed_psc(g,k):
    f = list(reversed(g))
    fp = [f[i]*(6-i) for i in range(6)]
    n = 2*k-1
    A = [([0]*i+c+[0]*n)[:n]
         for c,count in ((f,k-1),(fp,k)) for i in range(count)]
    return (-1)**comb(k,2)*det(A)

def signature(p):
    return len(p)-1, sum(c>0 for c in p), sum(c==0 for c in p), sum(c<0 for c in p)

# y=q-2. The q-degree bound 36 follows inductively from
# a(i-a)+binom(i-a,2)+binom(a,2)=binom(i,2).
C = [interpolate([gamma(y+2)[j] for y in range(37)]) for j in range(7)]
assert tuple(ev(p,71) for p in C) == gamma(73)
print("q=2 Gamma, square-free degree, variations and signs at -inf,0,+inf:",
      gamma(2),sturm(gamma(2)),flush=True)
print("Gamma coefficient signatures (degree, positive, zero, negative) in y:",
      [signature(p) for p in C])
print("Leading coefficient of each in q:",[p[-1] for p in C])

@cache
def gy(y):
    return tuple(ev(p,y) for p in C)

for q in (2,3,17):
    f = poly(gamma(q))
    assert signed_psc(gamma(q),6) == f.LC()*f.discriminant()

R = {}
for k in range(1,7):
    bound = 36*(2*k-1)
    p = interpolate([signed_psc(gy(y),k) for y in range(bound+1)])
    assert ev(p,bound+3) == signed_psc(gamma(bound+5),k)
    R[k] = p
    print("Signed PSC index",6-k,"signature",signature(p),
          "leading coefficient",p[-1],flush=True)

strict = lambda p: p[0]>0 and all(c>=0 for c in p)
if strict(C[6]) and strict(R[6]):
    print("All real q>=2 certified: leading coefficient and resultant never vanish;",
          "Gamma(0)=30*q^36 never vanishes; root count fixed by q=2.")
else:
    # Certify an eventual ray and specialize every remaining integer separately.
    def shift(p,s):
        r = [p[-1]]
        for c in p[-2::-1]:
            r = [s*r[0]+c]+[r[j-1]+s*r[j] for j in range(1,len(r))]+[r[-1]]
        return r
    s = 1
    while s <= 4096 and not all(strict(shift(p,s)) for p in (C[6],R[6])):
        s *= 2
    print("First certified dyadic shift in y:",s if s<=4096 else None,flush=True)
    if s <= 4096:
        outcomes = {}
        for q in range(2,s+3):
            degree,vs,_ = sturm(gy(q-2))
            key = (degree,tuple(vs))
            outcomes[key] = outcomes.get(key,0)+1
            if len(S.factorint(q)) == 1 and vs[0]-vs[1] < degree:
                print("COUNTEREXAMPLE:",q,gy(q-2),sturm(gy(q-2)),flush=True)
                break
        print("Integer specializations through ray endpoint:",outcomes)

top = max(len(p)-1 for p in C)
g_lim = [p[-1] if len(p)-1 == top else 0 for p in C]
top_scaled = max(len(p)-1+j for j,p in enumerate(C))
g_scaled = [p[-1] if len(p)-1+j == top_scaled else 0 for j,p in enumerate(C)]
print("Limit q^(-%d) Gamma_q(z):"%top,poly(g_lim).as_expr(),
      "square-free degree and variations:",sturm(g_lim)[:2])
print("Limit q^(-%d) Gamma_q(q*z):"%top_scaled,S.factor(poly(g_scaled).as_expr()))
```
