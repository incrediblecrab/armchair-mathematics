```python
from pathlib import Path
from tempfile import mkdtemp
import sys

work = Path(mkdtemp(prefix="lr8_prefix_"))
print("WORK", work, flush=True)
src = r'''
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import pickle

ROOT = Path(__file__).parent

def deficit(s,t):
    return (0,s,2,3,t,3,2,s,0)

def small_lr(lam,mu,nu,cap=None):
    if any(a>b for a,b in zip(lam,nu)) or sum(nu)-sum(lam)!=sum(mu):
        return 0
    cells=[(i,j) for i in range(len(nu)) for j in range(nu[i]-1,lam[i]-1,-1)]
    used=[0]*len(mu)
    tab={}
    def rec(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        lo=tab.get((i-1,j),-1)+1
        hi=min(i,tab.get((i,j+1),len(mu)-1))
        n=0
        for a in range(lo,hi+1):
            if used[a]>=mu[a] or (a and used[a]>=used[a-1]):
                continue
            tab[i,j]=a
            used[a]+=1
            n+=rec(k+1)
            used[a]-=1
            del tab[i,j]
            if cap is not None and n>=cap:
                return cap
        return n
    return rec(0)

def horns():
    out=[]
    for r in range(1,8):
        subs=list(combinations(range(8),r))
        shape={I:tuple(reversed([a-i for i,a in enumerate(I)])) for I in subs}
        size={I:sum(shape[I]) for I in subs}
        pre={I:tuple(sum(x<=j for x in I) for j in range(7)) for I in subs}
        by={}
        for K in subs:
            by.setdefault(size[K],[]).append(K)
        for I in subs:
            for J in subs:
                for K in by.get(size[I]+size[J],()):
                    if small_lr(shape[I],shape[J],shape[K],2)!=1:
                        continue
                    a=tuple(u-v for S in (I,J) for u,v in zip(pre[S],pre[K]))
                    assert min(a)>=0
                    out.append((r,I,J,K,a))
    return out

def paths(s,t):
    d=deficit(s,t)
    base=max(0,t-6)
    @lru_cache(None)
    def children(i,p):
        res=[]
        for old in product(*(range(min(x,d[i])+1) for x in p)):
            z=d[i]-sum(old)
            if z>=0:
                q=old+(z,)
                n=tuple(a-b for a,b in zip(p,old))
                b=tuple(max(0,a-b-(base if j==3 else 0))
                        for j,(a,b) in enumerate(zip(p,q[1:])))
                res.append((q,n,b))
        return res
    out=Counter()
    def visit(i,p,prev_n,L,B):
        if i==9:
            out[L+B]+=1
            return
        for q,n,b in children(i,p):
            if i>=2:
                # The lower row uses letters <= j; the upper uses letters < j.
                z=max(sum(n[:j+1])-sum(prev_n[:j]) for j in range(i-1))
                l=L+(max(0,z-(base if i==5 else 0)),)
            else:
                l=L
            bb=tuple(max(x,y) for x,y in zip(B,b))+B[len(b):]
            visit(i+1,q,n,l,bb)
    visit(1,(),(),(),(0,)*7)
    return out

def build_boundary(s,t,g):
    v=list(g)
    for j in (3,10):
        v[j]+=max(0,t-6)
    l,m=[tuple(sum(a[j:]) for j in range(8)) for a in (v[:7],v[7:])]
    d=deficit(s,t)
    n=tuple(x+y+d[i]-d[i+1] for i,(x,y) in enumerate(zip(l,m)))
    return l,m,n

def save(name,obj):
    (ROOT/name).write_bytes(pickle.dumps(obj,protocol=5))

def load(name):
    return pickle.loads((ROOT/name).read_bytes())
'''
(work/"prefix.py").write_text(src)
sys.path.insert(0,str(work))
import prefix as p
from collections import Counter
from random import Random

H=p.horns()
print("Horn inequalities by rank", sorted(Counter(x[0] for x in H).items()), flush=True)
assert len(H)==8499
p.save("horns.pkl",H)
rng=Random(42)
for s in (1,2):
    last=None
    for t in (4,5,6,7,8,9,10,20):
        P=p.paths(s,t)
        caps=tuple(map(max,zip(*P)))
        print("s,t",s,t,"paths",sum(P.values()),"distinct requirement vectors",len(P),
              "caps",caps,"same histogram as preceding t",P==last,flush=True)
        if t<=9:
            p.save(f"p{s}_{t}.pkl",P)
        if t>=10:
            assert P==last
        last=P
        if t in (4,9):
            counts=[]
            for _ in range(60):
                g=tuple(rng.randrange(4) for _ in range(14))
                l,m,n=p.build_boundary(s,t,g)
                if min(n)<0 or any(x<y for x,y in zip(n,n[1:])):
                    continue
                count=sum(mult for req,mult in P.items() if all(a<=b for a,b in zip(req,g)))
                if count>25:
                    continue
                assert p.small_lr(l,m,n,26)==count,(l,m,n,count)
                counts.append(count)
            print("independent cell-reading recounts",counts,flush=True)
```
