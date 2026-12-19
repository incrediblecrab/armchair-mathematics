```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import comb, exp, log, frexp, ldexp
from time import monotonic
import numpy as np

start = monotonic()

def ix(h,i,j):
    return i*(2*h+3-i)//2+j

@lru_cache(None)
def grid(h):
    return tuple(np.array(v,dtype=np.intp) for v in zip(*(
        (i,j,h-i-j) for i in range(h+1) for j in range(h-i+1))))

def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(maxsize=10)
def stencil(n,r):
    h,s,H = n//2,n%2,(n+r)//2
    t = {}
    for par in (0,1):
        for i in range(r+1):
            a = [ch(2*l+par+r-i,i) for l in range(h+1)]
            b = [ch(2*l+par+r-i-1,i-1) for l in range(h+1)]
            t[par,i] = a,b,max(a)
    @lru_cache(None)
    def arr(par,i,obj):
        return tuple(np.array(v,dtype=object if obj else np.int64) for v in t[par,i][:2])
    out = []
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
            obj = 6*t[1-s,i][2]*t[s,j][2]*t[s,k][2]>=2**63
            a,ap = (v[I] for v in arr(1-s,i,obj))
            b,bp = (v[J] for v in arr(s,j,obj))
            c,cp = (v[K] for v in arr(s,k,obj))
            w = (a*b-ap*bp)*c-(a*bp+ap*b+2*ap*bp)*cp
            keep = w!=0
            if np.any(keep):
                out.append((ix(H,I+da,J+db)[keep], ix(h,I,J)[keep], w[keep]))
    return out

@lru_cache(maxsize=100)
def F(p):
    if not p:
        return np.array([1],dtype=object)
    h = sum(p)//2
    f = F(p[:-1])
    out = np.zeros((h+1)*(h+2)//2,dtype=object)
    for targets,sources,w in stencil(sum(p[:-1]),p[-1]):
        out[targets] += f[sources]*w
    return out

@lru_cache(None)
def trees(p):
    if not p:
        return 1
    n,r = sum(p[:-1]),p[-1]
    c,rem = divmod((n+1)*comb(n+2*r+1,r),n+2*r+1)
    assert rem==0
    return c*trees(p[:-1])

@lru_cache(None)
def transform(d):
    return [[comb(d-2*j,k-j) for j in range(k)] for k in range(d//2+1)]

def gamma(row):
    d = len(row)-1
    assert row==row[::-1]
    g = []
    for k,m in enumerate(transform(d)):
        g.append(int(row[k])-sum(c*v for c,v in zip(m,g)))
    assert g[0]>0 and g[-1]>0 and min(g)>=0
    return g

def dyad(v):
    m,e = frexp(v)
    return ldexp(round(m*2**33),e-33)

def sign(g,v):
    a,b = v.as_integer_ratio()
    shift = b.bit_length()-1
    z = g[-1]
    for j,c in enumerate(reversed(g[:-1]),1):
        z = (c<<(shift*j))-a*z
    return (z>0)-(z<0)

methods = Counter()

def brackets(g):
    q = len(g)-1
    if not q:
        methods["constant"]+=1
        return []
    if q==1:
        v = g[0]/g[1]
        l,r = dyad(v*(1-1e-6)),dyad(v*(1+1e-6))
        assert sign(g,l)==1 and sign(g,r)==-1
        methods["linear"]+=1
        return [(l,v,r)]
    lg = np.array([log(c) for c in g])
    scale = (lg[0]-lg[-1])/q
    a = lg+scale*np.arange(q+1)
    w = np.exp(a-max(a))
    for rev in (False,True):
        rr = np.roots(w if rev else w[::-1])
        if not np.all((rr.imag==0)&(rr.real<0)):
            continue
        vs = -rr.real
        vs = sorted(exp(scale)/vs if rev else exp(scale)*vs)
        out = []
        last,s = 0,1
        for v in vs:
            l,r = dyad(v*(1-1e-6)),dyad(v*(1+1e-6))
            if not (last<l<r and sign(g,l)==s and sign(g,r)==-s):
                break
            out.append((l,float(v),r))
            last,s = r,-s
        if len(out)==q:
            methods["dyadic"]+=1
            return out
    import sympy as sp
    P = sp.Poly.from_list(g[::-1],sp.Symbol("x"),domain=sp.ZZ)
    iv = P.intervals()
    if sum(m for _,m in iv)!=q:
        return None
    sq = P.sqf_part()
    out = []
    for (a,b),m in reversed(iv):
        if a!=b:
            while b==0:
                a,b = sq.refine_root(a,b,steps=8)
            a,b = sq.refine_root(a,b,eps=abs(b)/10**9)
        assert b<0
        l,r = Fraction(-b),Fraction(-a)
        out.extend([(l,float((l+r)/2),r)]*m)
    methods["exact isolation"]+=1
    return out

def weak(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in weak(n-i,k-1):
                yield (i,)+tail

# Fixed total 120: one singleton and five blocks <=25. This enumerates
# every ordered profile of that form, not just the permutations of one list.
family = set()
for deficits in weak(6,5):
    longs = tuple(25-a for a in deficits)
    for j in range(6):
        family.add(longs[:j]+(1,)+longs[j:])
assert len(family)==1260

best = {}
row7lo,row7hi = [float("inf")]*26,[0]*26
row7mingap,row7maxgap = {},{}
done = neg = minusone = rowdeg = 0
for p in sorted(family):
    if monotonic()-start>252:
        break
    f = F(p)
    assert sum(f)==trees(p)
    for i in range(1,60):
        d = 60-i
        a = ix(60,i,0)
        row = list(f[a:a+d+1])
        g = gamma(row)
        bs = brackets(g)
        if bs is None:
            print("RECONSTRUCT INDEPENDENTLY",p,i,"row",row,"gamma",g,flush=True)
            raise SystemExit
        q = len(g)-1
        neg += q
        minusone += d-2*q
        rowdeg += d
        if q<2:
            continue
        gap,j = min((log(bs[j+1][1]/bs[j][1]),j) for j in range(q-1))
        rec = (gap,p,i,j,bs[j][1],bs[j+1][1])
        if q not in best or rec<best[q]:
            best[q] = rec
        if i==7:
            assert q==26
            for j,(l,_,r) in enumerate(bs):
                row7lo[j] = min(row7lo[j],l)
                row7hi[j] = max(row7hi[j],r)
            row7mingap[p] = gap
    done += 1
    if done in (300,700,1100):
        print("completed",done,"elapsed",round(monotonic()-start,1),flush=True)

q,rec = min(best.items(),key=lambda x:x[1])
print("completed",done,"of",len(family),"methods",dict(methods),
      "negative gamma roots",neg,"minus-one roots",minusone,"row degree total",rowdeg)
print("closest overall: gamma degree; gap, profile, i, pair index, root magnitudes",q,rec)
print("per-degree minimum log gaps",[(q,round(v[0],6)) for q,v in sorted(best.items())])
print("row 7 range of within-profile minimum gaps",min(row7mingap.values()),max(row7mingap.values()))
ratios = [Fraction(b)/Fraction(a) for a,b in zip(row7hi,row7lo[1:])]
j = min(range(25),key=ratios.__getitem__)
print("row 7 common separating slots",sum(v>1 for v in ratios),"of 25",
      "worst envelope ratio and index",ratios[j],j)
j = rec[3]
print("row 7 cross-family envelope at closest slot",j,
      "upper bound on smaller magnitude",Fraction(row7hi[j]),
      "lower bound on larger magnitude",Fraction(row7lo[j+1]))

effects = []
for p,gap in row7mingap.items():
    for k in range(5):
        sw = p[:k]+(p[k+1],p[k])+p[k+2:]
        if p<sw and sw in row7mingap:
            b = row7mingap[sw]
            effects.append((min(gap,b)/max(gap,b),p,sw,gap,b))
print("distinct adjacent swaps compared on row 7",len(effects),"largest effect",min(effects))
print("elapsed",round(monotonic()-start,2))
```
