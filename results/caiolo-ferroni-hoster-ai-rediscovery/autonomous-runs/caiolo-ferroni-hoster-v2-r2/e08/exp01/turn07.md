```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, lcm
from time import monotonic

# Find the sharp minimum of the signed FULL G(t), rather than of just
# the contribution from flags passing through A. All bounds are integral.
X = 1 << 110
C = [(-1)**j * ((X**(j+1)-1)//(X-1)) for j in range(21)]
A = [(-X)**j for j in range(21)]
DB = [1]
for q in range(1,21):
    DB.append(-sum(comb(q,j)*C[q-j]*DB[j] for j in range(q)))

@cache
def layer(P,q):
    if not P or P[-1][1] == 0:
        return (DB[q],)
    m,s = P[-1]
    lo = [0]*s
    for k in range(min(m,s-1)+1):
        for j,z in enumerate(layer(P[:-1],q+k)[:s-k]):
            lo[j+k] += comb(m,k)*z
    top = -sum(v*C[s-j] for j,v in enumerate(lo))
    for k in range(q):
        top -= comb(q,k)*sum(z*C[s+q-j-k] for j,z in enumerate(layer(P,k)))
    return (*lo,top)

def nested(n,a,u,v):
    b,c = a+u,a+v
    P = ((n-c,n-c-1),(c-b,n-b-2),(b-a,n-a-3),(a,n-5))
    r = n-5
    L = layer(P,0)
    h = sum(L[j]*(A[r-j]-C[r-j]) for j in range(r))
    co = []
    for _ in range(r):
        h,z = divmod(h,X)
        co.append(z)
    assert h == 0 and co == co[::-1]
    g = []
    for k in range((r-1)//2+1):
        g.append(co[k]-sum(z*comb(r-1-2*i,k-i) for i,z in enumerate(g)))
    return tuple(g)

def calibration(n):
    w = {}
    for a in range(2,n-2):
        m = n-a
        for u in range(1,m-1):
            for v in range(u+1,m):
                k,l = v-u,m-v
                c = Counter()
                for h,b,t in ((u,v,1),(1,v,k),(u,u+1,l),(1,u+1,l),
                              (1,2,2*k*l+l*(l-1))):
                    c[a,h,b] += t
                pivot = c.pop((a,u,v))
                g = list(nested(n,a,u,v))
                for key,mult in c.items():
                    if mult:
                        for j,z in enumerate(w[key]):
                            g[j] -= mult*z
                w[a,u,v] = tuple(Fraction(z,pivot) for z in g)
    den = lcm(*(z.denominator for v in w.values() for z in v))
    layer.cache_clear()
    return den,{k:tuple(int(z*den) for z in row) for k,row in w.items()}

@cache
def parts(n,lo=1):
    if not n: return ((),)
    return tuple((i,)+p for i in range(lo,n+1) for p in parts(n-i,i))

def lines(p,B):
    used = {e for b in B for e in combinations(b,2)}
    assert len(used) == sum(comb(len(b),2) for b in B)
    return (*B,*(e for e in combinations(range(len(p)),2) if e not in used))

def full(n,obj,W,den):
    a,p,B = obj
    g = [0]*((n-6)//2+1)
    for b in lines(p,B):
        v = sum(p[i] for i in b)
        for i in b:
            for j,z in enumerate(W[a,p[i],v]):
                g[j] += z
    assert all(z%den==0 for z in g)
    return tuple(z//den for z in g)

def optimize(n,V):
    canonical = (n-3,(1,1,1),())
    best = 6*V[n-3,1,2],canonical
    pencils = []
    for a in range(2,n-2):
        m = n-a
        lower = {u:min(sum(V[a,u,u+t] for t in s) for s in parts(m-u) if len(s)>=2)
                 for u in range(1,m-1)}
        for p in parts(m):
            if len(p)<3: continue
            lb = sum(lower[u] for u in p)
            if lb<best[0]: pencils.append((lb,a,p))
    opened = nodes = 0
    for lb,a,p in sorted(pencils):
        if lb>=best[0]: break
        opened += 1
        k = len(p)
        edges = tuple(combinations(range(k),2))
        edgeid = {e:i for i,e in enumerate(edges)}
        pc = [V[a,p[i],p[i]+p[j]]+V[a,p[j],p[i]+p[j]] for i,j in edges]
        base = sum(pc)
        if base<best[0]: best = base,(a,p,())
        cand = []
        first = {}
        for size in range(3,k):
            for b in combinations(range(k),size):
                ix = tuple(edgeid[e] for e in combinations(b,2))
                v = sum(p[i] for i in b)
                w = sum(pc[e] for e in ix)-sum(V[a,p[i],v] for i in b)
                if w>0:
                    mask = sum(1<<e for e in ix)
                    first.setdefault(tuple(p[i] for i in b),len(cand))
                    cand.append((b,ix,mask,w))
                    if base-w<best[0]: best = base-w,(a,p,(b,))
        def solve(ids,value,B):
            nonlocal best,nodes
            nodes += 1
            if value<best[0]: best = value,(a,p,B)
            if not ids: return
            prices = {}
            total = 0
            for i in ids:
                b,ix,mask,w = cand[i]
                total += w
                h = (w+len(ix)-1)//len(ix)
                for e in ix: prices[e] = max(prices.get(e,0),h)
            if value-min(total,sum(prices.values()))>=best[0]: return
            # Every completion either uses an eligible block on this edge
            # (uniquely), or leaves the edge unused by all large blocks.
            freq = Counter(e for i in ids for e in cand[i][1])
            e = min(freq,key=freq.get)
            bit = 1<<e
            on = sorted((i for i in ids if cand[i][2]&bit),key=lambda i:-cand[i][3])
            off = [i for i in ids if not cand[i][2]&bit]
            for i in on:
                b,ix,mask,w = cand[i]
                solve([j for j in off if not cand[j][2]&mask],value-w,B+(b,))
            solve(off,value,B)
        for i in sorted(first.values(),key=lambda i:-cand[i][3]):
            b,ix,mask,w = cand[i]
            solve([j for j,(b1,_,m1,_) in enumerate(cand) if len(b1)<=len(b) and not m1&mask],
                  base-w,(b,))
    return best,opened,nodes

exps = {10:(0,),11:(2,),12:(3,0),13:(4,1),14:(5,2,0),15:(5,3,0),
        16:(6,4,1,0),17:(7,4,2,0),18:(8,5,3,1,0),19:(8,5,3,2,0),
        20:(9,6,4,2,0,-1)}
start = monotonic()
for n,es in exps.items():
    den,W = calibration(n)
    d = (n-6)//2
    canon = (n-3,(1,1,1),())
    gc = full(n,canon,W,den)
    print("n",n,"canonical U_(n-5,n-3) G",gc,flush=True)
    for j,e in enumerate(es,1):
        t = -Fraction(2)**(-e)
        f = tuple((-1)**j*t.numerator**i*t.denominator**(d-i) for i in range(d+1))
        dot = lambda row: sum(x*y for x,y in zip(row,f))
        V = {k:dot(v) for k,v in W.items()}
        (z,obj),op,no = optimize(n,V)
        g = full(n,obj,W,den)
        assert z == den*dot(g) and z>0
        print("  t",t,"sharp signed value",Fraction(z,den*t.denominator**d),
              "sharp/canonical",Fraction(z,den*dot(gc)),
              "minimizer","canonical" if obj==canon else (obj,g),
              "pencils/nodes",op,no,"sec",round(monotonic()-start,1),flush=True)
```
