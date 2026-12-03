```python
from functools import lru_cache
from collections import Counter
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

def bin0(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def insert(f,n,r):
    # Multivariate Good inversion for A/x=1+U1 and its cyclic analogues.
    h,s,H = n//2,n%2,(n+r)//2
    out = np.zeros((H+1)*(H+2)//2,dtype=object)
    tabs = {}
    for par in (0,1):
        for i in range(r+1):
            t = [bin0(2*l+par+r-i,i) for l in range(h+1)]
            v = [bin0(2*l+par+r-i-1,i-1) for l in range(h+1)]
            tabs[par,i] = t,v,max(t)
    @lru_cache(None)
    def arrays(par,i,obj):
        return tuple(np.array(x,dtype=object if obj else np.int64)
                     for x in tabs[par,i][:2])
    for i in range(r+1):
        for j in range(r+1-i):
            k = r-i-j
            da,db,dc = (1-s+r)//2-i,(s+r)//2-j,(s+r)//2-k
            L,M,Q = max(0,-da),max(0,-db),max(0,-dc)
            g = h-L-M-Q
            if g < 0:
                continue
            I,J,K = grid(g)
            I,J,K = I+L,J+M,K+Q
            obj = 6*tabs[1-s,i][2]*tabs[s,j][2]*tabs[s,k][2] >= 2**63
            a,ap = (v[I] for v in arrays(1-s,i,obj))
            b,bp = (v[J] for v in arrays(s,j,obj))
            c,cp = (v[K] for v in arrays(s,k,obj))
            w = (a*b-ap*bp)*c-(a*bp+ap*b+2*ap*bp)*cp
            out[ix(H,I+da,J+db)] += f[ix(h,I,J)]*w
    return out

@lru_cache(maxsize=180)
def profile(p):
    if not p:
        return np.array([1],dtype=object)
    return insert(profile(p[:-1]),sum(p[:-1]),p[-1])

def count(p):
    n,v = 0,1
    for r in p:
        w,rem = divmod(comb(n+2*r+1,r)*(n+1),n+2*r+1)
        assert not rem
        n,v = n+r,v*w
    return v

def gamma(row):
    d = len(row)-1
    assert row == row[::-1]
    g = []
    for k in range(d//2+1):
        g.append(int(row[k])-sum(c*comb(d-2*j,k-j) for j,c in enumerate(g)))
    assert all(c>=0 for c in g)
    while g and not g[-1]:
        g.pop()
    return g

def dyadic(v):
    m,e = frexp(v)
    return ldexp(round(m*2**34),e-34)

def bounds(v):
    return dyadic(v*(1-2e-6)),dyadic(v*(1+2e-6))

def sign(g,v):
    a,b = float(v).as_integer_ratio()
    shift = b.bit_length()-1
    z = g[-1]
    for k,c in enumerate(reversed(g[:-1]),1):
        z = (c << (shift*k))-a*z
    return (z>0)-(z<0)

def certified(g,vs):
    last = 0
    s = 1
    for v in vs:
        if not (isfinite(v) and v>0):
            return False
        a,b = bounds(v)
        if not (last<a<b and sign(g,a)==s and sign(g,b)==-s):
            return False
        last,s = b,-s
    return len(vs)==len(g)-1

def rootvalues(g):
    q = len(g)-1
    if not q:
        return [],"constant"
    if q==1:
        return [g[0]/g[1]],"linear"
    lg = np.array([log(c) if c else -np.inf for c in g])
    scale = (lg[0]-lg[-1])/q
    a = lg+scale*np.arange(q+1)
    w = np.exp(a-max(a))
    for rev in (False,True):
        rr = np.roots(w if rev else w[::-1])
        if np.all((rr.imag==0)&(rr.real<0)):
            z = -rr.real
            vs = sorted(exp(scale)/z if rev else exp(scale)*z)
            if certified(g,vs):
                return vs,"reverse" if rev else "forward"
    v = g
    for it in range(1,8):
        v = [c*c+2*sum((-1 if j&1 else 1)*v[k-j]*v[k+j]
                        for j in range(1,min(k,q-k)+1)) for k,c in enumerate(v)]
        if min(v)<=0:
            break
        if it>=4:
            vs = [exp((log(a)-log(b))/(2**it)) for a,b in zip(v,v[1:])]
            if certified(g,vs):
                return vs,"graeffe"+str(it)
    import sympy as sp
    P = sp.Poly.from_list(g[::-1],sp.Symbol("x"),domain=sp.ZZ)
    intervals = P.intervals()
    if sum(m for _,m in intervals)!=q:
        return None,"suspect"
    sq = P.sqf_part()
    vs = []
    for (a,b),m in reversed(intervals):
        if a!=b:
            while b==0:
                a,b = sq.refine_root(a,b,steps=8)
            a,b = sq.refine_root(a,b,eps=abs(b)/10**9)
        assert b<0
        vs.extend([float(-(a+b)/2)]*m)
    return vs,"exact-isolation"

db = {}
methods = Counter()
totals = Counter()

def scan(p):
    if p in db:
        return
    f = profile(p)
    assert sum(f)==count(p),p
    h = sum(p)//2
    best = {}
    for i in range(1,h):
        d = h-i
        a = ix(h,i,0)
        row = list(f[a:a+d+1])
        g = gamma(row)
        if not g:
            continue
        q = len(g)-1
        k = next(j for j,c in enumerate(g) if c)
        vs,how = rootvalues(g[k:])
        if vs is None:
            print("RECONSTRUCT INDEPENDENTLY:",p,i,"row ascending",row,
                  "gamma ascending",g,flush=True)
            raise SystemExit
        methods[how] += 1
        totals["negative gamma roots with multiplicity"] += q-k
        totals["zero gamma roots with multiplicity"] += k
        totals["row roots with multiplicity"] += d-k
        totals["minus-one roots with multiplicity"] += d-2*q
        if len(vs)>=2:
            gap,j = min((log(b/a),j) for j,(a,b) in enumerate(zip(vs,vs[1:])))
            rec = (gap,p,i,j,float(vs[j]),float(vs[j+1]))
            if q not in best or rec<best[q]:
                best[q] = rec
    db[p] = best

def random_profile(rng):
    N = rng.randint(40,95)
    prob = rng.choice([.12,.28,.48,.7,.85])
    mode = rng.randrange(4)
    parts,last = [],False
    while N:
        large = (rng.random()<prob if mode<2 else
                 (not last if mode==2 else (last if rng.random()<.78 else not last)))
        large = large and N>=8
        r = rng.randint(8,min(25,N)) if large else rng.randint(1,min(3,N))
        parts.append(r)
        N,last = N-r,large
    if mode==1:
        rng.shuffle(parts)
    if not any(r>=8 for r in parts) or not any(r<=3 for r in parts):
        return random_profile(rng)
    return tuple(parts)

def winners(ps):
    best = {}
    for p in ps:
        for q,rec in db[p].items():
            if q not in best or rec<best[q]:
                best[q] = rec
    return best

rng = random.Random(510137)
anchor = (25,1,18,3,22,2,24)
scan(anchor)
while len(db)<160 and time.monotonic()-start<88:
    scan(random_profile(rng))
prefixes = list(db)
wb = winners(prefixes)
print("prefixes",len(prefixes),"rows",sum(methods.values()),
      "min gap by gamma degree",[(q,round(v[0],6)) for q,v in sorted(wb.items())],
      flush=True)

leaders = list(dict.fromkeys([wb[q][1] for q in sorted(wb,reverse=True)]+[anchor]))
extensions,swaps = set(),set()
comparisons = []
swcomp = []
for r in (1,25,3,8,2,16):
    for p in leaders:
        if time.monotonic()-start>242:
            break
        ext = p+(r,)
        scan(ext)
        extensions.add(ext)
        for q in db[p].keys() & db[ext].keys():
            comparisons.append((db[ext][q][0]/db[p][q][0],q,p,ext))
        sw = p[:-1]+(r,p[-1])
        if sw!=ext:
            scan(sw)
            swaps.add(sw)
            for q in db[ext].keys() & db[sw].keys():
                a,b = db[ext][q][0],db[sw][q][0]
                swcomp.append((min(a,b)/max(a,b),q,ext,sw,a,b))

for p in leaders:
    for j in range(len(p)-1):
        if time.monotonic()-start>254:
            break
        if p[j]!=p[j+1]:
            s = p[:j]+(p[j+1],p[j])+p[j+2:]
            scan(s)
            swaps.add(s)

wa = winners(db)
q,closest = min(wa.items(),key=lambda t:t[1])
gap,p,i,j,v1,v2 = closest
print("unique profiles",len(db),"N range",min(map(sum,db)),max(map(sum,db)),
      "leaders",len(leaders),"extensions",len(extensions),"swaps",len(swaps))
print("methods",dict(methods),"totals",dict(totals))
print("final min gaps",[(q,round(v[0],7)) for q,v in sorted(wa.items())])
print("closest: q,gap,profile,i,pair index from smallest magnitude,root magnitudes",
      q,closest)
h = sum(p)//2
a = ix(h,i,0)
g = gamma(list(profile(p)[a:a+h-i+1]))
for v in (v1,v2):
    lo,hi = bounds(v)
    print("exact dyadic bracket for -root; signs of G(-v)",
          lo.as_integer_ratio(),hi.as_integer_ratio(),sign(g,lo),sign(g,hi))
if comparisons:
    print("extension lowered same-degree profile minimum in",
          sum(r[0]<1-1e-5 for r in comparisons),"of",len(comparisons),
          "largest shrink (ratio,q,before,after)",min(comparisons))
if swcomp:
    print("largest matched-degree swap effect (ratio,q,orders,gaps)",min(swcomp))
print("elapsed",round(time.monotonic()-start,2))
```
