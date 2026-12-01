```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, prod, factorial
from time import monotonic
import sympy as sp

N = 9
base = 1 << 160
m = base + 2
shift = 160*N
clock = monotonic()
y = sp.Symbol("y")
t = sp.Symbol("t")

@cache
def subs(v):
    return tuple(product(*(range(i+1) for i in v)))

def diff(v,w):
    return tuple(i-j for i,j in zip(v,w))

def choose(v,w):
    return prod(comb(i,j) for i,j in zip(v,w))

@cache
def eqparts(v):
    if not any(v):
        return {():1}
    j = next(i for i,a in enumerate(v) if a)
    e = tuple(int(i==j) for i in range(len(v)))
    d = defaultdict(int)
    for p,k in eqparts(diff(v,e)).items():
        d[tuple(sorted(p+(e,)))] += k
        for h,b in enumerate(p):
            u = tuple(a+c for a,c in zip(b,e))
            d[tuple(sorted(p[:h]+(u,)+p[h+1:]))] += k
    return dict(d)

fall = [0,1]
for k in range(2,N+1):
    fall.append(fall[-1]*(m-k+1))

Vtx = [[i for i in range(N) if s>>i&1] for s in range(1<<N)]
compress = [[sum(1<<j for j,i in enumerate(vs) if a>>i&1)
             for a in range(1<<N)] for vs in Vtx]

def induced(A,s):
    return tuple(compress[s][A[i]] for i in Vtx[s])

def connected(A):
    seen = 1
    front = 1
    while front:
        nei = 0
        for i in Vtx[front]:
            nei |= A[i]
        front = nei & ~seen
        seen |= front
    return seen==(1<<len(A))-1

types, lower, rk = {}, {}, {}
def intern(n,d):
    key = n,tuple(sorted(d.items()))
    if key not in types:
        i = len(types)+1
        types[key] = i
        rk[i] = n
        lower[i] = {**d,(i,):1}
    return types[key]

@cache
def graphic(A):
    n = len(A)
    if n<=1:
        return (),{():1}
    S = (1<<n)-1
    d = defaultdict(int)
    for s in range(1,S,2):
        a = graphic(induced(A,s))[0]
        if a is not None:
            for b,k in graphic(induced(A,S^s))[1].items():
                d[tuple(sorted(a+b))] += k
    if not connected(A):
        return None,dict(d)
    i = intern(n-1,d)
    return (i,),lower[i]

@cache
def rank(p):
    return sum(rk[i] for i in p)

@cache
def sums(p):
    if len(p)==1:
        d = lower[p[0]]
    else:
        d = {():1}
        for i in p:
            dd = defaultdict(int)
            for a,k in d.items():
                for b,w in lower[i].items():
                    dd[tuple(sorted(a+b))] += k*w
            d = dd
    out = [0]*rank(p)
    for a,k in d.items():
        if a!=p:
            out[rank(a)] += k*inv(a)
    return tuple(out)

def geom(u,d):
    return sum(u<<(shift*j) for j in range(d+1))

@cache
def inv(p):
    if not p:
        return 1
    n = rank(p)
    return sum((-1)**(n-j+1)*geom(u,n-j) for j,u in enumerate(sums(p)))

def unpack(h):
    rows = []
    for i in range(N):
        row = []
        for j in range(N):
            h,w = divmod(h+base//2,base)
            row.append(w-base//2)
        rows.append(row)
    assert h==0 and rows==rows[::-1]
    G=[]
    for i in range(5):
        G.append(tuple(rows[i][k]-sum(comb(8-2*j,i-j)*a[k]
                                      for j,a in enumerate(G)) for k in range(N)))
    return tuple(G)

def family(C):
    @cache
    def decorated(v):
        n = sum(v)
        if n==1:
            return {():1}
        active = tuple(a if any(C[i][j]==1 and v[j]>int(i==j) for j in range(3))
                       else 0 for i,a in enumerate(v))
        free = diff(v,active)
        d = defaultdict(int)
        for blocks,k in eqparts(active).items():
            nodes = [(i,j) for j,b in enumerate(blocks) for i,a in enumerate(b) for _ in range(a)]
            nodes += [(i,-1) for i,a in enumerate(free) for _ in range(a)]
            A = [0]*n
            for u,(i,h) in enumerate(nodes):
                for w in range(u):
                    j,l = nodes[w]
                    if C[i][j]==2 or (C[i][j]==1 and h==l):
                        A[u] |= 1<<w
                        A[w] |= 1<<u
            p = graphic(tuple(A))[0]
            if p is not None:
                d[p] += k*(fall[len(blocks)]*m**sum(free) if blocks else m**(n-1))
        return dict(d)
    @cache
    def parts(v):
        if not any(v):
            return {():1}
        j = next(i for i,a in enumerate(v) if a)
        d = defaultdict(int)
        for w in subs(v):
            if w[j]:
                k = choose(v,w)*w[j]//v[j]
                for a,h in decorated(w).items():
                    for b,u in parts(diff(v,w)).items():
                        d[tuple(sorted(a+b))] += k*h*u
        return dict(d)
    @cache
    def zero(v):
        d = defaultdict(int,parts(v))
        for w in subs(v):
            if not any(w) or w==v:
                continue
            i = zero(w)
            k = choose(v,w)
            for a,u in parts(diff(v,w)).items():
                d[tuple(sorted((i,)+a))] += k*u
        return intern(sum(v),d)
    def compute(v):
        h = sum((-1)**(N-j+1)*geom(u,N-j-1) for j,u in enumerate(sums((zero(v),))))
        return unpack(h)
    return compute

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b):
                c[i+j] += u*v
    return c

def lin(*args):
    return [sum(c*v for (c,_),v in zip(args,row)) for row in zip(*(p for _,p in args))]

def discriminant(G):
    a,b,c,d,e = G
    I = lin((12,mul(a,e)),(-3,mul(b,d)),(1,mul(c,c)))
    J = lin((72,mul(mul(a,c),e)),(9,mul(mul(b,c),d)),(-27,mul(a,mul(d,d))),
            (-27,mul(e,mul(b,b))),(-2,mul(c,mul(c,c))))
    q = lin((4,mul(mul(I,I),I)),(-1,mul(J,J)))
    assert not any(v%27 for v in q)
    return tuple(v//27 for v in q)

def at(p,u):
    h = 0
    for v in reversed(p):
        h = h*u+v
    return h

def poly(p,z):
    return sp.Poly.from_list(list(reversed(p)),z)

def independent(b,C):
    return all(not C[i][j] or not (b[i] and b[j]>int(i==j))
               for i in range(3) for j in range(i,3))

seen, exceptions, hist = set(), [], Counter()
smallest, coeffmin, count = None, None, 0
for mid in (2,1,0):
    C = ((2,2,0),(2,mid,1),(0,1,1))
    compute = family(C)
    for a in range(1,8):
        for b in range(1,9-a):
            c = 9-a-b
            if min(a+b,b+c)<3 or (b==1 and mid!=2):
                continue
            v = a,b,c
            G = compute(v)
            count += 1
            # At m=1 all gains coincide: characteristic polynomial is
            # P_underlying(q-1), since every coordinate is nonzero.
            mu1 = sum(k*(-1)**len(p)*factorial(len(p)) for p,k in eqparts(v).items()
                      if all(independent(u,C) for u in p))
            assert at(G[0],-1)==(-1)**N*mu1
            if G in seen:
                continue
            seen.add(G)
            g = tuple(p[0] for p in G)
            P = poly(g,y)
            D = discriminant(G)
            assert D[0]==P.discriminant()
            roots = P.count_roots(-sp.oo,0)
            hist[roots,max(i for i,h in enumerate(D) if h)] += 1
            if min(D)<0 or D[0]<=0 or min(g)<=0 or min(map(min,G))<0 or roots!=4:
                exceptions.append((mid,v,G,D))
            if smallest is None or D[0]<smallest[0]:
                smallest = D[0],mid,v,g
            u = min(h for h in D if h>0)
            coeffmin = u if coeffmin is None else min(coeffmin,u)
            if v==(3,3,3):
                print("balanced:",mid,g,D[0],"negative Sturm count",roots,flush=True)
    print("intersection treatment",mid,"layouts so far",count,"seconds",int(monotonic()-clock),flush=True)

print("layouts, distinct symbolic quartics, Sturm/degree histogram",count,len(seen),sorted(hist.items()))
print("least D(0) with layout and quartic; least positive D coefficient",smallest,coeffmin)
print("symbolic sign exceptions",len(exceptions),flush=True)
for mid,v,G,D in exceptions:
    cuts = {0}
    for p in (D,G[0],G[-1]):
        P = poly(p,t)
        if not P.is_zero:
            for (l,h),_ in P.intervals(inf=0,eps=sp.Rational(1,4)):
                cuts.update(max(0,int(u)+j) for u in (l,h) for j in (-1,0,1,2))
    for j in sorted(cuts):
        g = tuple(at(p,j) for p in G)
        P = poly(g,y)
        if P.sqf_part().count_roots(-sp.oo,0)!=P.sqf_part().degree():
            print("candidate",mid,v,j+2,g,at(D,j),flush=True)
```
