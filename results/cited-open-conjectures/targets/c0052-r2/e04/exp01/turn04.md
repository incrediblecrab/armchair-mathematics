```python
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import comb, log, exp, frexp, ldexp, isfinite
import random, time
import numpy as np

start = time.monotonic()

@lru_cache(None)
def grid(h):
    return tuple(np.array(v, dtype=np.intp) for v in zip(*(
        (i,j,h-i-j) for i in range(h+1) for j in range(h-i+1))))

def ix(h,i,j):
    return i*(2*h+3-i)//2+j

def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0

def insert(f,n,r):
    h,s,H = n//2,n%2,(n+r)//2
    out = np.zeros((H+1)*(H+2)//2,dtype=object)
    tabs = {}
    for par in (0,1):
        for i in range(r+1):
            t = [choose(2*l+par+r-i,i) for l in range(h+1)]
            v = [choose(2*l+par+r-i-1,i-1) for l in range(h+1)]
            tabs[par,i] = t,v,max(t)
    @lru_cache(None)
    def arr(par,i,obj):
        return tuple(np.array(a,dtype=object if obj else np.int64)
                     for a in tabs[par,i][:2])
    for i in range(r+1):
        for j in range(r+1-i):
            k = r-i-j
            da,db,dc = (1-s+r)//2-i,(s+r)//2-j,(s+r)//2-k
            L,M,Q = max(0,-da),max(0,-db),max(0,-dc)
            g = h-L-M-Q
            if g<0:
                continue
            I,J,K = grid(g)
            I,J,K = I+L,J+M,K+Q
            obj = 6*tabs[1-s,i][2]*tabs[s,j][2]*tabs[s,k][2]>=2**63
            a,ap = (v[I] for v in arr(1-s,i,obj))
            b,bp = (v[J] for v in arr(s,j,obj))
            c,cp = (v[K] for v in arr(s,k,obj))
            w = (a*b-ap*bp)*c-(a*bp+ap*b+2*ap*bp)*cp
            out[ix(H,I+da,J+db)] += f[ix(h,I,J)]*w
    return out

@lru_cache(maxsize=240)
def F(p):
    return (np.array([1],dtype=object) if not p else
            insert(F(p[:-1]),sum(p[:-1]),p[-1]))

@lru_cache(None)
def size(p):
    if not p:
        return 1
    n,r = sum(p[:-1]),p[-1]
    a,b = divmod((n+1)*comb(n+2*r+1,r),n+2*r+1)
    assert b==0
    return size(p[:-1])*a

@lru_cache(None)
def transform(d):
    return [[comb(d-2*j,k-j) for j in range(k)] for k in range(d//2+1)]

def gamma(row):
    d = len(row)-1
    assert row==row[::-1]
    g = []
    for k,cs in enumerate(transform(d)):
        g.append(int(row[k])-sum(c*v for c,v in zip(cs,g)))
    assert min(g)>=0
    while g and not g[-1]:
        g.pop()
    return g

def dyad(x):
    m,e = frexp(x)
    return ldexp(round(m*2**32),e-32)

def sgn(g,a,b):
    # Sign at -a/b, without rational division.
    z = g[-1]
    if b&(b-1)==0:
        t = b.bit_length()-1
        for j,c in enumerate(reversed(g[:-1]),1):
            z = (c<<(j*t))-a*z
    else:
        t = 1
        for c in reversed(g[:-1]):
            t *= b
            z = c*t-a*z
    return (z>0)-(z<0)

def brackets(g,vs):
    if len(vs)!=len(g)-1:
        return None
    bs = []
    s,last = 1,0
    for v in vs:
        if not (isfinite(v) and v>0):
            return None
        a,b = dyad(v*(1-2e-6)),dyad(v*(1+2e-6))
        if not last<a<b:
            return None
        A,B = a.as_integer_ratio(),b.as_integer_ratio()
        if sgn(g,*A)!=s or sgn(g,*B)!=-s:
            return None
        bs.append((float(v),A,B))
        s,last = -s,b
    return bs

def roots(g):
    q = len(g)-1
    if not q:
        return [],"constant"
    if q==1:
        bound = (g[0],g[1])
        return [(g[0]/g[1],bound,bound)],"linear"
    lg = np.array([log(c) if c else -np.inf for c in g])
    scale = (lg[0]-lg[-1])/q
    a = lg+scale*np.arange(q+1)
    w = np.exp(a-max(a))
    for rev in (False,True):
        rr = np.roots(w if rev else w[::-1])
        if np.all((rr.imag==0)&(rr.real<0)):
            z = -rr.real
            bs = brackets(g,sorted(exp(scale)/z if rev else exp(scale)*z))
            if bs is not None:
                return bs,"dyadic"
    v = g
    for it in range(1,8):
        v = [c*c+2*sum((-1 if j&1 else 1)*v[k-j]*v[k+j]
                        for j in range(1,min(k,q-k)+1)) for k,c in enumerate(v)]
        if min(v)<=0:
            break
        if it>=4:
            bs = brackets(g,[exp((log(a)-log(b))/2**it) for a,b in zip(v,v[1:])])
            if bs is not None:
                return bs,"graeffe-dyadic"
    import sympy as sp
    P = sp.Poly.from_list(g[::-1],sp.Symbol("x"),domain=sp.ZZ)
    iv = P.intervals()
    if sum(m for _,m in iv)!=q:
        return None,"suspect"
    bs = []
    sq = P.sqf_part()
    for (a,b),m in reversed(iv):
        if a!=b:
            while b==0:
                a,b = sq.refine_root(a,b,steps=8)
            a,b = sq.refine_root(a,b,eps=abs(b)/10**9)
        assert b<0
        A,B = Fraction(-b),Fraction(-a)
        bs += [(float((A+B)/2),A.as_integer_ratio(),B.as_integer_ratio())]*m
    return bs,"isolation"

db,byrow = {},{}
methods,stats = Counter(),Counter()
cert_lower = None

def scan(p):
    global cert_lower
    if p in db:
        return
    f = F(p)
    assert sum(f)==size(p),p
    h = sum(p)//2
    best,rs = {},{}
    for i in range(1,h):
        d = h-i
        a = ix(h,i,0)
        row = list(f[a:a+d+1])
        g = gamma(row)
        if not g:
            continue
        q = len(g)-1
        k = next(j for j,v in enumerate(g) if v)
        bs,method = roots(g[k:])
        if bs is None:
            print("SUSPECT",p,i,"row",row,"gamma",g,flush=True)
            raise SystemExit
        methods[method] += 1
        stats["negative_gamma"] += q-k
        stats["zero_gamma"] += k
        stats["minus_one"] += d-2*q
        stats["row_degree"] += d-k
        if len(bs)<2:
            continue
        for (_,_,(a,b)),(_,(c,e),_) in zip(bs,bs[1:]):
            # Lower bound on adjacent magnitude ratio, rounded DOWN.
            bound = (10**6*c*b)//(e*a)
            cert_lower = bound if cert_lower is None else min(cert_lower,bound)
        gap,j = min((log(bs[j+1][0]/bs[j][0]),j) for j in range(len(bs)-1))
        rec = (gap,p,i,j,bs[j][0],bs[j+1][0])
        rs[i] = rec
        if q not in best or rec<best[q]:
            best[q] = rec
    db[p],byrow[p] = best,rs

rng = random.Random(20261203)
def parts(n,lo,hi):
    length = rng.randint((n+hi-1)//hi,n//lo)
    a = []
    for j in range(length-1,-1,-1):
        u = rng.randint(max(lo,n-j*hi),min(hi,n-j*lo))
        a.append(u)
        n -= u
    return a

prefixes = {}
for n in (71,83,95):
    group = set()
    for sm in (1,3,7,n//4,n//2,n-25,n-16,n-8):
        for rep in range(2):
            a = parts(sm,1,3)+parts(n-sm,8,25)
            rng.shuffle(a)
            up = tuple(sorted(a))
            alt = tuple(up[j//2] if j%2==0 else up[-1-j//2] for j in range(len(up)))
            group.update((tuple(a),up,up[::-1],alt))
    for p in sorted(group):
        scan(p)
    prefixes[n] = group

leaders = []
for n,group in prefixes.items():
    qs = sorted(set.union(*(set(db[p]) for p in group)))
    wins = {q:min(db[p][q] for p in group if q in db[p]) for q in qs}
    # Rank within BOTH prefix size and gamma degree. Take the overall closest,
    # and up to two other distinct profiles winning the most degree classes.
    votes = Counter(w[1] for w in wins.values())
    top = min(wins.values())[1]
    selected = [top]+[p for p in sorted(votes,key=lambda p:(-votes[p],p)) if p!=top][:2]
    leaders.extend(selected)
    print("stratum",n,"prefixes",len(group),"degree range",(qs[0],qs[-1]),
          "closest",min(wins.values())[:3],"leaders",len(selected),flush=True)

rs = (1,2,3,*range(8,26))
extensions,swaps,splits = set(),set(),set()
same_i,same_q,sw_effect = [],[],[]
for p in leaders:
    for r in rs:
        e = p+(r,)
        scan(e)
        extensions.add(e)
        for q,a in db[p].items():
            if q in db[e]:
                b = db[e][q]
                same_q.append((b[0]/a[0],q,p,r))
            if a[2] in byrow[e]:
                b = byrow[e][a[2]]
                same_i.append((b[0]/a[0],q,a[2],p,r))
        sw = p[:-1]+(r,p[-1])
        if sw!=e:
            scan(sw)
            swaps.add(sw)
            for q in db[e].keys() & db[sw].keys():
                a,b = db[e][q][0],db[sw][q][0]
                sw_effect.append((min(a,b)/max(a,b),q,e,sw,a,b))
    for r in rs:
        if 25-r in rs:
            e = p+(r,25-r)
            scan(e)
            splits.add(e)

def overall(ps):
    return min((rec,q) for p in ps for q,rec in db[p].items())

print("N range",min(map(sum,db)),max(map(sum,db)),"unique profiles",len(db),
      "seeds",sum(map(len,prefixes.values())),"targeted leaders",len(leaders),
      "extensions",len(extensions),"boundary swaps",len(swaps),"two-block endings",len(splits))
print("methods",dict(methods),"stats",dict(stats),
      "universal certified adjacent ratio lower bound",cert_lower,"/ 1000000")
for name,ps in (("extensions",extensions),("swaps",swaps),("splits",splits)):
    print(name,"closest",overall(ps))
print("same-i shrinking",sum(a[0]<1-1e-5 for a in same_i),len(same_i),"strongest",min(same_i))
print("same-q shrinking",sum(a[0]<1-1e-5 for a in same_q),len(same_q),"strongest",min(same_q))
print("largest boundary swap effect",min(sw_effect))
rec,q = overall(db)
gap,p,i,j,x,y = rec
h = sum(p)//2
a = ix(h,i,0)
g = gamma(list(F(p)[a:a+h-i+1]))
print("overall closest gamma degree",q,"log gap, profile, i, pair index, root magnitudes",rec)
for v in (x,y):
    # Prefer readable decimal rational endpoints, certifying adjacent signs.
    t = int(v*10**7)
    for off in (0,1,2,5,10,20,50,100):
        l,r = t-off,t+1+off
        sl,sr = sgn(g,l,10**7),sgn(g,r,10**7)
        if sl*sr==-1:
            print("exact bracket numerators over 10^7; signs",l,r,sl,sr)
            break
print("elapsed",round(time.monotonic()-start,2))
```
