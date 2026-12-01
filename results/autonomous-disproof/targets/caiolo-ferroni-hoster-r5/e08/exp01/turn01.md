```python
from pathlib import Path
import tempfile, sys, time
work = Path(tempfile.mkdtemp(prefix="chow_pages_"))
src = r'''
from functools import cache
from itertools import permutations, product
from math import comb

# Four legs 01,23,45,67. The union of the last two is the only
# two-leg union that is a basis.
legs = (3,12,48,192)
ch = {legs[i]|legs[j] for i in range(4) for j in range(i+1,4)} - {240}
R = [min(4,b.bit_count()) - int(b in ch) for b in range(256)]
full = 255
@cache
def bits(b):
    return tuple(i for i in range(8) if b>>i&1)
@cache
def subsets(b):
    a=b
    result=[]
    while a:
        result.append(a)
        a=(a-1)&b
    return tuple(result+[0])
closure = [sum(1<<i for i in range(8) if R[b|1<<i]==R[b]) for b in range(256)]
coloops = [sum(1<<i for i in bits(b) if R[b^(1<<i)]<R[b]) for b in range(256)]
group=[]
for a,b in permutations((0,1)):
    for c,d in permutations((2,3)):
        for f in product(range(2),repeat=4):
            p=tuple(2*j+(u^f[i]) for i,j in enumerate((a,b,c,d)) for u in range(2))
            group.append(tuple(sum(1<<p[i] for i in bits(m)) for m in range(256)))
assert all({g[m] for m in ch}==ch for g in group)
reps=[m for m in range(256) if m==min(g[m] for g in group)]
def thresholds(m):
    return tuple(1+(m>>i&1) for i in range(8))

def gamma(c,n):
    assert len(c)==len(n)==8 and all(0<u<v for u,v in zip(c,n))
    sizes=[sum(c[i] for i in bits(b)) for b in range(256)]
    rank=[sizes[b]+R[b] for b in range(256)]
    r=rank[-1]
    # At any lower interval, F*(1) <= 2^r times its number of maximal
    # flags (Thm 4.9); the latter is at most |E|^r by ordered bases.
    K=r*(sum(n).bit_length()+1)+2
    Q=1<<K
    free=sum(1<<i for i in range(8) if n[i]==c[i]+1)
    removable=[co&free for co in coloops]
    atom=[tuple(comb(v,j) for j in range(u+1)) for u,v in zip(c,n)]
    def reduced(a):
        e=removable[a]
        return a^e, sizes[e]+e.bit_count()

    @cache
    def rows(b):
        # For each proper full-page subset a, count partial occupancies
        # by total size. Remove any full Boolean coloop pages afterward.
        cnt={}
        for a in subsets(b)[1:]:
            w=[1]
            for i in bits(b^a):
                hi=c[i]-((closure[a]>>i)&1)
                z=[0]*(len(w)+hi)
                for j,v in enumerate(atom[i][:hi+1]):
                    for h,u in enumerate(w):
                        z[j+h]+=v*u
                w=z
            core,offset=reduced(a)
            for t,v in enumerate(w,offset):
                key=core,t
                cnt[key]=cnt.get(key,0)+v
        return tuple((a,t,v) for (a,t),v in cnt.items())

    @cache
    def fh(b,k):
        s=rank[b]+k
        if not s:
            return 1,1
        V=[0]*s
        for j in range(k+1):
            C=comb(k,j)
            for a,t,v in rows(b):
                V[rank[a]+t+j]+=C*v*fh(a,t+j)[0]
            if j<k:
                V[rank[b]+j]+=C*fh(b,j)[0]
        T=U=0
        for d in range(1,s+1):
            v=V[s-d] if d%2==0 else -V[s-d]
            T+=v
            U+=v<<(K*d)
        # Props 4.6-4.7, with T=sum(-1)^d V and U=sum(-Q)^d V.
        h,rem=divmod(T-U,Q-1)
        assert not rem and h>0
        return h-U,h

    h=fh(*reduced(full))[1]
    H=tuple((h>>(K*j))&(Q-1) for j in range(r))
    assert h>>(K*r)==0 and H==H[::-1]
    g=[]
    for j in range((r-1)//2+1):
        g.append(H[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(g)))
    # Independent constant-term check using the spanning-subset
    # formula for mu and the page rank function.
    mu=0
    for b in range(256):
        if R[b]!=4: continue
        v=(-1)**b.bit_count()
        for i in range(8):
            v*=comb(n[i]-(b>>i&1),c[i])
        mu+=v
    assert g[0]==mu and min(g)>0
    rows.cache_clear()
    fh.cache_clear()
    return tuple(g)

def negcount(g):
    import sympy as sp
    x=sp.Symbol("x")
    p=sp.Poly.from_list(g[::-1],x,domain=sp.ZZ)
    s=p.sqf_part()
    return s.degree(),int(s.count_roots(-sp.oo,0))
'''
(work/"pages.py").write_text(src)
sys.path.insert(0,str(work))
import pages as p
from collections import Counter
print("WORK",str(work),flush=True)
print("group",len(p.group),"profile counts by number of threshold-2 pages",
      sorted(Counter(m.bit_count() for m in p.reps).items()),flush=True)
start=time.monotonic()
hist=Counter()
for m in p.reps:
    c=p.thresholds(m)
    g=p.gamma(c,tuple(v+1 for v in c))
    d,k=p.negcount(g)
    hist[(12+m.bit_count(),d,k)]+=1
    if m in (0,15,23,255):
        print("minimal sizes: threshold-2 mask",m,"gamma",g,flush=True)
print("minimal size (rank,squarefree gamma degree,negative roots):",sorted(hist.items()))
print("seconds",round(time.monotonic()-start,2))
```
