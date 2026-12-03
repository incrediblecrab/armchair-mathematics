```python
from math import comb
from functools import cache
from hashlib import sha256
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Compress the zero-top certificate: find which parameter pairs actually need
# graph covers. All transfers between pairs are checked with Python integers.
start = monotonic()
J = range(16)
pm = [(1 << j)-1 for j in J]
ab = [(a,b) for a in range(7) for b in range(7-a)]
H = (32768,12952,6946,2942,940,212,30,12952,5119,2030,680,169,27,
     6946,2030,584,134,23,2942,680,134,20,940,169,23,212,27,30)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))
@cache
def benchmark(z):
    p,q = z
    return max(2*L(p+2*r,r)*L(q+14-2*r,7-r) for r in range(8))
@cache
def weights(z):
    p,q = z
    return tuple(C(p,a)*C(q,b) for a,b in ab)
def pack(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

def residual_pairs():
    P = [(p,q) for q in range(2,154) for p in range(2,min(q,107)+1)
         if sum(x*h for x,h in zip(weights((p,q)),H)) > benchmark((p,q))]
    assert len(P) == 7448
    V = []
    for s in range(32768):
        h = max(2*(s&m).bit_count()-j for j,m in enumerate(pm))
        k = s.bit_count()
        V.extend((a,s,b) for a,b in ab if h >= max(2*a,2*(k+b)-15))
    a,s,b = np.array(V,dtype=np.int32).T
    pc = np.array([s.bit_count() for s in range(32768)],dtype=np.int8)
    k = pc[s]
    f,g = [],[]
    for j,m in enumerate(pm):
        c = pc[s&m]
        f.append([pack(c-a>=h) for h in range(23)])
        g.append([pack(15-j-k+c-b>=h) for h in range(23)])
    def row(u):
        a,s,b = u
        x=y=0
        for j,m in enumerate(pm):
            c=(s&m).bit_count()
            x |= f[j][j-c+a]
            y |= g[j][s.bit_count()-c+b]
        return x&y
    masks=[pack((a==x)&(b==y)) for x,y in ab]
    ranks=[pack(k==j) for j in J]
    def rk(k,t):
        if t<=0: return C(15,k)
        if t>k: return 0
        return max(sum(C(t+2*r,i)*C(15-t-2*r,k-i)
                       for i in range(t+r,min(k,t+2*r)+1))
                   for r in range((15-t)//2+1))
    rc=[[rk(k,max(2*a,2*k-15+2*b)) for k in J] for a,b in ab]
    def caps(D):
        v=[]
        for i,m in enumerate(masks):
            E=D&m
            n=E.bit_count()
            if n>H[i]//2:
                n=sum(min(c,(E&z).bit_count()) for c,z in zip(rc[i],ranks) if c)
            v.append(min(n,H[i]))
        return v
    w=np.array([weights(z) for z in P],dtype=np.int64)
    B=np.array([benchmark(z) for z in P],dtype=np.int64)
    assert max(map(sum,map(weights,P)))*max(H)<2**63
    failed=np.zeros(len(P),bool)
    D=(1<<len(V))-1
    for t in (6,5):
        seq=sorted(np.flatnonzero(a+b==t).tolist(),key=lambda i:((D&row(V[i])).bit_count(),i))
        for i in seq:
            failed |= (w[:,ab.index((V[i][0],V[i][2]))]>0)&(w@caps(D&row(V[i]))>B)
            D ^= 1<<i
    failed |= w@caps(D)>B
    core=sorted((z for z,bad in zip(P,failed) if bad), key=lambda z:(sum(z),z))
    assert len(core)==746
    return P,core

P,core=residual_pairs()
den=1<<65
@cache
def normalized(z):
    B=benchmark(z)
    return tuple(h*w/B for h,w in zip(H,weights(z)))

def transfer(z,seeds):
    if not seeds:
        return None
    # Primal variables are layer counts divided by their unconditional caps.
    # HiGHS merely suggests coefficients; never accept its objective as a bound.
    c=-np.array(normalized(z))
    res=linprog(c,A_ub=np.asarray([normalized(s) for s in seeds]),
                b_ub=np.ones(len(seeds)),bounds=(0,1),method="highs")
    if not res.success:
        raise ArithmeticError(res.message)
    w=weights(z)
    B=benchmark(z)
    terms=[]
    for s,dual in zip(seeds,res.ineqlin.marginals):
        if dual<0:
            m=round(float(-dual)*B/benchmark(s)*den)
            if m:
                terms.append((s,m))
    def evaluate(terms):
        coeff=[0]*28
        ub=0
        for s,m in terms:
            assert m>=0
            ub+=m*benchmark(s)
            for i,wi in enumerate(weights(s)):
                coeff[i]+=m*wi
        ub+=sum(h*max(0,den*wi-ci) for h,wi,ci in zip(H,w,coeff))
        return ub
    ub=evaluate(terms)
    # The target clique weight is integral; strict inequality below suffices.
    if ub < den*(B+1):
        return terms,ub//den
    return None

seeds=[]
for z in core:
    if transfer(z,seeds) is None:
        seeds.append(z)
print("forward seeds",len(seeds),"of",len(core),"seconds",round(monotonic()-start,1),flush=True)

# Remove redundant seeds without circular reasoning. At the end every pointer
# in a certificate is to a surviving seed, whose graph bound must be replayed.
for z in list(reversed(seeds)):
    others=[s for s in seeds if s!=z]
    if transfer(z,others) is not None:
        seeds=others
extra=[]
dual_digest=sha256()
max_terms=0
for z in core:
    if z in seeds: continue
    ans=transfer(z,seeds)
    if ans is None:
        # Integer-rounding losses on chained transfers can be avoided by
        # reinstating the point and using its already verified graph cover.
        seeds.append(z);extra.append(z)
        continue
    terms,ub=ans
    assert ub<=benchmark(z)
    max_terms=max(max_terms,len(terms))
    dual_digest.update((repr((z,terms,ub))+"\n").encode())
print("REPLAY SEEDS",sorted(seeds),"count",len(seeds),"reinstated",extra,
      "max dual terms",max_terms,"nonseed dual SHA",dual_digest.hexdigest(),
      "seconds",round(monotonic()-start,1),flush=True)

# Test whether the same small seed list would eliminate the 1,677-way tier
# branching from a standalone replay. Any failure here is already independently
# handled by that tier certificate, not a candidate or an unresolved clique.
others=[z for z in P if z not in set(core)]
still=[]
seedset=set(seeds)
digest=sha256()
checked=0
for z in others:
    if monotonic()-start > 248:
        break
    ans=transfer(z,seeds)
    checked+=1
    if ans is None:
        still.append(z)
    else:
        terms,ub=ans
        assert ub<=benchmark(z)
        digest.update((repr((z,terms,ub))+"\n").encode())
print("additional pairs tried",checked,"of",len(others),"still need tier caps",len(still),
      "examples",still[:15],"noncore transfers SHA",digest.hexdigest(),
      "elapsed",round(monotonic()-start,1),flush=True)
```
