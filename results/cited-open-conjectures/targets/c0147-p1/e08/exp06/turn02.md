```python
from itertools import permutations, accumulate
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, factorial, prod
import time
try:
    from gmpy2 import mpz as Z
except ImportError:
    try:
        from flint import fmpz as Z
    except ImportError:
        Z = int

def partitions(n, top):
    if n == 0:
        yield ()
    for i in range(min(n, top), 0, -1):
        for p in partitions(n-i, i):
            yield (i,) + p

def beads(p):
    return tuple(x+len(p)-1-i for i,x in enumerate(p))

@lru_cache(None)
def character(b, rho):
    if not rho:
        return 1
    r = rho[0]
    v = 0
    for i,x in enumerate(b):
        y = x-r
        if y >= 0 and y not in b:
            w = tuple(sorted(b[:i]+b[i+1:]+(y,), reverse=True))
            v += (-1)**sum(y<z<x for z in b)*character(w,rho[1:])
    return v

def projector(m, L):
    n = sum(m)
    shapes = sorted((a,b,n-a-b) for a in range(m[0],n+1)
                    for b in range(a+1) if 0<=n-a-b<=min(b,m[2]))
    assert shapes[0] == m
    ind = {p:i for i,p in enumerate(shapes)}
    rows = []
    for rho in partitions(n,L+2):
        ch = character(beads((L,L,L)),rho)*(-1)**(n-len(rho))
        if ch:
            z = prod(a**b*factorial(b) for a,b in Counter(rho).items())
            col = [(i,v) for i,p in enumerate(shapes) if (v:=character(beads(p),rho))]
            if col:
                rows.append((rho, ch*(factorial(n)//z), col))
    character.cache_clear()
    delta = (2,1,0)
    edges = []
    for j,p in enumerate(shapes):
        col = {}
        for a in set(permutations(p)):
            for e in permutations(delta):
                g = tuple(x+y-z for x,y,z in zip(a,e,delta))
                i = ind.get(g)
                if i is None or i>=j:
                    continue
                sign = (-1)**sum(e[u]<e[v] for u in range(3) for v in range(u+1,3))
                if i not in col:
                    col[i] = [0,Counter()]
                col[i][0] += sign
                for x,y in zip(a,e):
                    col[i][1][x,y] += sign
        edges.append(col)
    def evaluate(W,k):
        one = Z(1)
        V = [Z(0) for _ in shapes]
        for rho,c,col in rows:
            x = y = one
            for r in rho:
                x = (x<<(W*k*r))-x
                y = (y<<(W*r))-y
            z = (x//y)*c
            for i,h in col:
                V[i] += h*z
        norm = one
        for i,row in enumerate(m):
            for j in range(1,row+1):
                l = sum(t>=j for t in m[i+1:])
                norm *= 1-(one<<(W*(row-j+1+k*l)))
        eig = [sum(one<<(W*(x+k*y)) for x,y in zip(p,delta)) for p in shapes]
        v = [norm]
        for j in range(1,len(shapes)):
            num = Z(0)
            for i,(mult,dc) in edges[j].items():
                num -= mult*eig[0]*v[i]
                for (a,e),c in dc.items():
                    if c:
                        num += c*(v[i]<<(W*(a+e*k)))
            value,rem = divmod(num,eig[0]-eig[j])
            assert not rem
            v.append(value)
        total,rem = divmod(sum(a*b for a,b in zip(v,V)),factorial(n))
        assert not rem
        return total
    return evaluate

def divide(f,j):
    rem = f.copy()
    quot = {}
    for i in range(max(t for a,t in f),0,-1):
        for a in [a for a,t in rem if t==i]:
            c = rem.pop((a,i))
            quot[a,i-1] = -c
            key = a+j,i-1
            rem[key] = rem.get(key,0)+c
            if rem[key]==0:
                del rem[key]
    return quot,rem

def normalized(f,n,k,D):
    z = [0]*(D+1)
    for (a,i),c in f.items():
        d = a+i*k
        if d<=D:
            z[d] += c
    for _ in range(n):
        z = list(accumulate(z))
    return z

def differences(v):
    w = []
    while v:
        w.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return w

start = time.monotonic()
for r in (4,5):
    m = (3*r-1,2*r+1,r)
    L = 2*r
    n = sum(m)
    A = sum(comb(x,2) for x in m)
    B = sum((i+1)*x for i,x in enumerate(m))
    cap = factorial(L)*(2*L)**n
    W,K = cap.bit_length()+2,A+1
    ev = projector(m,L)
    z = int(ev(W,K))
    F = {}
    base = 1<<W
    for idx in range((B+1)*K):
        c = z % base
        if 2*c>=base:
            c -= base
        z = (z-c)>>W
        if c:
            assert abs(c)<=cap
            F[idx%K,idx//K] = c
    assert not z
    assert all(F.get((A-a,B-i))==(-1)**n*c for (a,i),c in F.items())
    p = (m[0]-1)//3
    assert ev(2,p+1)==sum(c*(Z(1)<<(2*(a+(p+1)*i))) for (a,i),c in F.items())
    G = F
    multiplicities = []
    for j in range(1,p+1):
        G,rem = divide(G,j)
        assert not rem
        extra = 0
        test = G
        while True:
            test,rem = divide(test,j)
            if rem:
                break
            extra += 1
        multiplicities.append(1+extra)

    # Keep the original simple-root shift: nothing below S+2k is retested.
    S = p*(p+1)//2
    H = A+S+2
    print("family",r,m,"F terms",len(F),"root orders",multiplicities,
          "simple-root S",S,"G layers (valuation,lead,min)",
          [(min(a for a,t in G if t==i),G[min(a for a,t in G if t==i),i],
            min(c for (a,t),c in G.items() if t==i)) for i in range(3)],flush=True)
    stats = Counter()
    zero = defaultdict(list)
    first = []
    hit = None
    for k in range(p+1,2*H):
        D = 3*k-1
        coeff = [0]*(D+1)
        for (a,i),c in G.items():
            if i<=2 and a+k*i<=D:
                coeff[a+k*i] += c
        for j in range(1,p+1):
            step = k-j
            for d in range(D,step-1,-1):
                coeff[d] -= coeff[d-step]
        for _ in range(n):
            coeff = list(accumulate(coeff))
        band = coeff[2*k:]
        assert band==normalized(F,n,k,S+D)[S+2*k:]
        if k<p+5:
            first.append((k,band))
        for h,c in enumerate(band):
            stats[(c>0)-(c<0)] += 1
            if c==0:
                zero[k].append(h)
            if c<0 and hit is None:
                hit = (m,(3,)*L,k,S+2*k+h,c)
    print("finite",p+1,2*H-1,"signs",dict(stats),"zeros (k,h)",
          dict(zero),"first bands",first,"hit",hit,flush=True)

    # For max(h,u)>=H, u=k-h-1, layers >=4 cannot enter.
    # Layers 0..2 are on fixed polynomial/zero branches, and layer 3
    # depends on u alone and vanishes on the unbounded-u strips.
    size = S+5*(H+n)+8
    layer = []
    for i in range(4):
        z = [0]*(size+1)
        for (a,t),c in F.items():
            if t==i:
                z[a]=c
        for _ in range(n):
            z=list(accumulate(z))
        layer.append(z)
    def value(h,u):
        k=h+u+1
        d=S+2*k+h
        return sum(layer[i][d-i*k] for i in range(4) if d>=i*k)
    dif = []
    corners = []
    for j in range(H):
        for vs in ([value(j,H+x) for x in range(n)],
                   [value(H+x,j) for x in range(n)]):
            corners.append(vs[0])
            dif.extend(differences(vs))
    square = [differences([value(H+x,H+y) for y in range(n)]) for x in range(n)]
    corners.append(square[0][0])
    for y in range(n):
        dif.extend(differences([s[y] for s in square]))
    print("infinite Newton",r,"H",H,"count",len(dif),"negative",
          sum(x<0 for x in dif),"zero",dif.count(0),"min corner",min(corners),
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
