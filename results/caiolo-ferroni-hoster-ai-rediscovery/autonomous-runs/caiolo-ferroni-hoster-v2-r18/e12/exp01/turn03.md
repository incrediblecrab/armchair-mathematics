```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, gcd
from time import monotonic

@lru_cache(None)
def geometry(q):
    pts = [v for v in product(range(q), repeat=4)
           if any(v) and next(c for c in v if c) == 1]
    planes = {sum(1 << i for i,v in enumerate(pts) if sum(a*b for a,b in zip(u,v)) % q == 0)
              for u in pts}
    lines = {u & v for u in planes for v in planes if u != v}
    lev = [[0], [1 << i for i in range(len(pts))], sorted(lines), sorted(planes), [(1 << len(pts))-1]]
    subs = sum(lev, [])
    dim = {u:d for d,ls in enumerate(lev) for u in ls}
    A = sum(1 << i for i,v in enumerate(pts) if not any(v[2:]))
    B = sum(1 << i for i,v in enumerate(pts) if not any(v[:2]))
    typ = {u:(dim[u],dim[u&A],dim[u&B]) for u in subs}
    rep = {s:u for u,s in typ.items()}
    inside = {w:[v for v in subs if v&w == v] for w in subs}
    return subs,dim,A,B,typ,rep,inside

def dual(q,a,b):
    subs,dim,A,B,typ,rep,inside = geometry(q)
    cap = {u:u.bit_count()+(a-1)*(u&A).bit_count()+(b-1)*(u&B).bit_count() for u in subs}
    @lru_cache(None)
    def bases(v,w):
        k = dim[w]-dim[v]
        if not k: return 1
        z = sum(bases(v,h)*(cap[w]-cap[h]) for h in inside[w]
                if dim[h]==dim[w]-1 and h&v==v)
        assert not z%k
        return z//k
    terms = {}
    for s,u in rep.items():
        dest = {}
        for w in subs:
            if u&w != u: continue
            h = dest.setdefault(typ[w],Counter())
            for v in inside[w]:
                if u&v != u: continue
                k = dim[w]-dim[v]
                z = (-1)**k*bases(v,w)
                for l in inside[v]:
                    if u&l==u:
                        d = dim[v]-dim[l]
                        h[cap[l],k] += z*(-1)**d*q**(d*(d-1)//2)
        terms[s] = {t:[(v,k,c) for (v,k),c in h.items() if c] for t,h in dest.items()}
    @lru_cache(None)
    def ext(s,m):
        out = {}
        for t,ls in terms[s].items():
            f = [0]*(cap[rep[t]]-m+1)
            for v,k,c in ls:
                for j in range(v-m+1): f[j+k] += c*comb(v-m,j)
            for j,c in enumerate(f):
                assert c>=0
                if c: out[t,m+j] = c
        return out
    mult = ext(typ[0],0)
    r = cap[subs[-1]]-4
    states = sorted(mult,key=lambda v:r-v[1]+v[0][0])
    rk = [r-m+t[0] for t,m in states]
    assert rk.count(0)==rk.count(r)==1
    ix = {v:i for i,v in enumerate(states)}
    down = []
    for i,(t,m) in enumerate(states):
        row = {ix[u]:c for u,c in ext(t,m).items()}
        assert row.pop(i)==1 and all(rk[j]<rk[i] for j in row)
        down.append(row)
    return rk,down,[mult[v] for v in states]

def add(a,b,c=1):
    for j,v in enumerate(b): a[j] += c*v

def tmul(a,p):
    z = [0]*(len(a)+p)
    v = 0
    for j in range(len(z)):
        if j<len(a): v+=a[j]
        if j>p: v-=a[j-p-1]
        z[j] = -v if p%2 else v
    return z

def gamma(a,n):
    b = a.copy()
    g = []
    for j in range(n//2+1):
        g.append(b[j])
        for k in range(n-2*j+1): b[j+k] -= g[-1]*comb(n-2*j,k)
    assert not any(b)
    return g

def layers(rk,down,mult):
    r = rk[-1]
    J = []
    up = [{} for _ in rk]
    for i,row in enumerate(down):
        k = rk[i]
        h = [int(i==0)]+[0]*k
        bucket = {}
        for j,c in row.items():
            up[j][i] = c
            p = k-rk[j]
            if p not in bucket: bucket[p] = [0]*(rk[j]+1)
            add(bucket[p],J[j],c)
        for p,v in bucket.items(): add(h,tmul(v,p),-1)
        J.append(h)
    A = [[0]*(r+1) for _ in range(r+1)]
    H = [None]*len(rk)
    for i in reversed(range(len(rk))):
        k = rk[i]
        s = r-k
        bucket = {}
        for j,c in up[i].items():
            p = rk[j]-k
            if p not in bucket: bucket[p] = [0]*(s-p+1)
            add(bucket[p],H[j],c)
        h = [0]*(s+1)
        h[s] = (-1)**s*mult[i]
        for p,v in bucket.items(): add(h,tmul(v,p),-1)
        H[i] = h
        b = h.copy()
        for p,v in bucket.items(): add(b,v,(-1)**p)
        for u,c in enumerate(J[i]):
            if c:
                for v,d in enumerate(b): A[k][u+v] += c*d
    G = [gamma(h,r) for h in A]
    assert G[-1]==gamma(J[-1],r) and not any(G[-2])
    assert all(not g[0] for g in G[:-1]) and G[-1][0]>0
    return G,gamma(H[0],r-1)

def at(G,Q):
    return [sum(g[j]*Q**k for k,g in enumerate(G)) for j in range(len(G[0]))]

def primitive(a):
    while a and not a[-1]: a.pop()
    if a:
        d = gcd(*a)
        if d>1: a[:] = [v//d for v in a]
    return a

def sturm(g):
    g = primitive(g.copy())
    assert g and g[0]
    h = primitive([j*g[j] for j in range(1,len(g))])
    S = [g]
    while h:
        S.append(h)
        u = g.copy()
        while len(u)>=len(h):
            k = len(u)-len(h)
            c = u[-1]*(1 if h[-1]>0 else -1)
            u = [v*abs(h[-1]) for v in u]
            for j,v in enumerate(h): u[k+j] -= c*v
            primitive(u)
        g,h = h,[-v for v in u]
    def var(a):
        s = [v>0 for v in a if v]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return len(S[0])-1,len(S[-1])-1,var([v[-1]*(-1)**(len(v)-1) for v in S]),var([v[0] for v in S])

def scaled_eval(g,t):
    n,d = t.numerator,t.denominator
    z,p = g[-1],1
    for c in reversed(g[:-1]):
        p *= d
        z = z*n+c*p
    return z

def fixed_sign(c,L):
    # Sufficient exact test for positivity throughout [L,infty).
    z = 0
    for v in reversed(c):
        z = z*L+v
        if z<0: break
    else: return z>0
    b = c.copy()
    for i in range(1,len(b)):
        for j in reversed(range(i-1,len(b)-1)):
            b[j] += L*b[j+1]
    return b[0]>0 and min(b)>=0

def cuts(G,L):
    r = len(G)-1
    d = len(G[-1])-1
    out = []
    sign = -1
    for e in range(-2*r-4,r+6):
        for j in range(8,16):
            t = -Fraction(j,8)*Fraction(2)**e
            if sign*scaled_eval(G[-1],t)<=0: continue
            if fixed_sign([sign*scaled_eval(g,t) for g in G],L):
                out.append(t)
                if len(out)==d: return out
                sign = -sign
    return out

start = monotonic()
for q,a,b in [(2,1,1),(3,1,1),(2,2,3),(3,1,3),(2,1,9),(2,6,6),(3,3,3)]:
    rk,down,m = dual(q,a,b)
    G,h = layers(rk,down,m)
    if (q,a,b)==(2,1,1):
        assert h==[511,653599,30992090,228005263,306327217,38786762]
        print("binary PG(3,2) dual: J gamma",G[-1],"cone Q=2 gamma",at(G,2),flush=True)
    d = rk[-1]//2
    sj = sturm(G[-1])
    finite = {q**k:sturm(at(G,q**k)) for k in (1,2,4)}
    print("q,a,b",q,a,b,"base rank",rk[-1],"types",len(rk),
          "J (degree,gcd degree,V(-inf),V(0))",sj,"finite",finite,flush=True)
    if sj!=(d,0,d,0) or any(v!=(d,0,d,0) for v in finite.values()):
        print("inspect",q,a,b,G,flush=True)
        break
    for k in (1,2,4,8):
        C = cuts(G,q**k)
        if len(C)==d:
            below = {q**j:sturm(at(G,q**j)) for j in range(1,k)}
            print("all-Q cuts from",q**k,"strictly alternating at 0 then",list(map(str,C)),
                  "below threshold",below,"elapsed",round(monotonic()-start,2),flush=True)
            break
    else:
        print("no uniform cuts found on grid",flush=True)
    if monotonic()-start>210: break
```
