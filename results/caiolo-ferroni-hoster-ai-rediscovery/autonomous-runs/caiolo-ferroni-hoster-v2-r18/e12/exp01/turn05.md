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
    planes = {sum(1 << i for i,v in enumerate(pts)
                  if sum(a*b for a,b in zip(u,v)) % q == 0) for u in pts}
    lines = {u & v for u in planes for v in planes if u != v}
    lev = [[0], [1 << i for i in range(len(pts))], sorted(lines), sorted(planes),
           [(1 << len(pts))-1]]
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
    cap = {u:u.bit_count()+(a-1)*(u&A).bit_count()+(b-1)*(u&B).bit_count()
           for u in subs}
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
        terms[s] = {t:[(v,k,c) for (v,k),c in h.items() if c]
                    for t,h in dest.items()}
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
    independent = sum((-1)**dim[w]*bases(0,w) for w in subs)
    bases.cache_clear()
    return rk,down,[mult[v] for v in states],independent

def cone(rk,down,mult):
    r = rk[-1]
    flags = []
    up = [[] for _ in rk]
    for i,row in enumerate(down):
        flags.append(1 if i==0 else sum(c*flags[j] for j,c in row.items()
                                        if rk[j]+1==rk[i]))
        for j,c in row.items(): up[j].append((i,c))
    # Every prefix/suffix pair of chains refines to a full flag. On that
    # flag choose two boundary ranks and at most r optional ranks; the
    # product of the T factors has coefficient 1-norm at most 2^r.
    bound = flags[-1]*4**r*(r+1)**2
    bits = bound.bit_length()+2
    X = 1 << bits
    mask = X-1
    def tsum(bucket):
        z = sum(((-1)**p)*((v << ((p+1)*bits))-v)
                for p,v in enumerate(bucket) if v)
        v,rem = divmod(z,X-1)
        assert rem==0
        return v
    def unpack(v,n):
        out = []
        for j in range(n+1):
            c = v & mask
            if c>=X//2: c-=X
            assert abs(c)<=bound
            out.append(c)
            v = (v-c) >> bits
        assert v==0
        return out
    def gamma(v,n):
        h = unpack(v,n)
        g = []
        for j in range(n//2+1):
            g.append(h[j])
            for k in range(n-2*j+1): h[j+k] -= g[-1]*comb(n-2*j,k)
        assert not any(h)
        return g
    J = []
    for i,row in enumerate(down):
        k = rk[i]
        bucket = [0]*(k+1)
        for j,c in row.items(): bucket[k-rk[j]] += c*J[j]
        J.append(int(i==0)-tsum(bucket))
    H = [0]*len(rk)
    A = [0]*(r+1)
    for i in reversed(range(len(rk))):
        k = rk[i]; s = r-k
        bucket = [0]*(s+1)
        for j,c in up[i]: bucket[rk[j]-k] += c*H[j]
        H[i] = (((-1)**s*mult[i]) << (bits*s))-tsum(bucket)
        B = H[i]+sum(bucket[::2])-sum(bucket[1::2])
        A[k] += J[i]*B
    G = [gamma(v,r) for v in A]
    assert G[-1]==gamma(J[-1],r) and not any(G[-2])
    assert all(g[0]==0 for g in G[:-1])
    return G,gamma(H[0],r-1)

def at(G,Q):
    return [sum(c*Q**i for i,c in enumerate(col)) for col in zip(*G)]

def prim(a):
    while a and not a[-1]: a.pop()
    if a:
        d = gcd(*a)
        if d>1: a[:] = [v//d for v in a]
    return a

def sturm(g):
    g = prim(g.copy())
    h = prim([j*g[j] for j in range(1,len(g))])
    S = [g]
    while h:
        S.append(h)
        u = g.copy()
        while len(u)>=len(h):
            k = len(u)-len(h)
            c = u[-1]*(1 if h[-1]>0 else -1)
            u = [v*abs(h[-1]) for v in u]
            for j,v in enumerate(h): u[k+j] -= c*v
            while u and not u[-1]: u.pop()
        g,h = h,prim([-v for v in u])
    def var(a):
        s = [v>0 for v in a if v]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return len(S[0])-1,len(S[-1])-1,var([v[-1]*(-1)**(len(v)-1) for v in S]),var([v[0] for v in S])

def scaled_eval(g,t):
    n,d = t.numerator,t.denominator
    assert d & (d-1)==0
    shift = d.bit_length()-1
    v = g[-1]
    for j,c in enumerate(reversed(g[:-1]),1): v = v*n+(c << (j*shift))
    return v

def positive_on(c,L):
    z = 0
    for v in reversed(c):
        z = z*L+v
        if z<0: break
    else: return z>0
    c = c.copy()
    for i in range(1,len(c)):
        for j in reversed(range(i-1,len(c)-1)): c[j] += L*c[j+1]
    return c[0]>0 and min(c)>=0

def cuts(G,L):
    r = len(G)-1; d = r//2
    chosen = []
    sign = -1
    for e in range(-2*r-4,r+6):
        for j in range(8,16):
            t = -Fraction(j,8)*Fraction(2)**e
            if sign*scaled_eval(G[-1],t)<=0: continue
            if positive_on([sign*scaled_eval(g,t) for g in G],L):
                chosen.append(t)
                if len(chosen)==d: return chosen
                sign = -sign
    return chosen

def margin(g):
    d = len(g)-1
    return min(Fraction(g[i]**2*i*(d-i),
                        g[i-1]*g[i+1]*(i+1)*(d-i+1)) for i in range(1,d))

start = monotonic()
groups = sorted((q**3+q*q+q+1+(q+1)*(s-2),q,s)
                for q,S in [(2,27),(3,14)] for s in range(2,S+1))
count = 0
trend = Counter()
best = {}
unresolved = []
for n,q,s in groups:
    for a in range(1,s//2+1):
        b = s-a
        rk,down,m,ind = dual(q,a,b)
        G,h = cone(rk,down,m)
        assert rk[-1]==n-4 and G[-1][0]==h[0]==ind
        if (q,a,b)==(2,1,1):
            assert G[-1]==[511,655286,32154347,263482645,464726543,138150926]
            assert at(G,2)==[1046528,1382078355,72336577584,648694295817,1283758154537,438544999205]
        d = rk[-1]//2
        sj = sturm(G[-1])
        if sj!=(d,0,d,0):
            print("J exception",q,a,b,G[-1],sj,flush=True)
        C = cuts(G,q)
        if len(C)!=d or sj!=(d,0,d,0):
            finite = [(q**k,sturm(at(G,q**k))) for k in (1,2,4)]
            unresolved.append((q,a,b,len(C),sj,finite))
            print("exception",unresolved[-1],flush=True)
        else:
            assert len(C)==len(set(C)) and G[-1][0]>0
        gq = at(G,q)
        if min(gq)>0 and min(G[-1])>0:
            x,y = margin(G[-1]),margin(gq)
            trend[q,(y>x)-(y<x)] += 1
            for key,v in [((q,"J"),x),((q,"finite"),y)]:
                if key not in best or v<best[key][0]: best[key]=(v,a,b)
        count+=1
    print("completed n,q,sum",n,q,s,"total",count,"exceptions",len(unresolved),
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235: break
print("total",count,"exceptions",unresolved,"Q=q vs J margin signs",dict(trend),
      "minima (floor(1e8 R),a,b)",{k:(10**8*v.numerator//v.denominator,a,b)
                                    for k,(v,a,b) in best.items()},flush=True)
```
