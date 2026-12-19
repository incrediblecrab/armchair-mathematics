```python
from pathlib import Path
from importlib.util import find_spec
from itertools import combinations
from collections import Counter
import sys, time, pickle

work = Path("/home/runner/work/_temp/w/sivaraman22-3n6zjp8s")
sys.path.insert(0, str(work))
from search import bits, extensions, add, game, paths

src = r'''
from itertools import combinations
from search import bits, extensions, add
from functools import lru_cache
try:
    import igraph as ig
except ImportError:
    ig = None
try:
    import pynauty as pn
except ImportError:
    pn = None

def canon(H):
    n = len(H)
    if pn is not None:
        return pn.certificate(pn.Graph(n, adjacency_dict={i:list(bits(a)) for i,a in enumerate(H)}))
    if ig is not None:
        G = ig.Graph(n, [(i,j) for i,a in enumerate(H) for j in bits(a) if j>i])
        s = G.canonical_permutation()
        return tuple(sorted((min(s[i],s[j]),max(s[i],s[j])) for i,a in enumerate(H) for j in bits(a) if j>i))
    def refine(P):
        while True:
            Q = []
            for part in P:
                if part & (part-1) == 0:
                    Q.append(part)
                    continue
                groups = {}
                for i in bits(part):
                    k = tuple((H[i] & p).bit_count() for p in P)
                    groups[k] = groups.get(k,0) | 1<<i
                Q.extend(groups[k] for k in sorted(groups))
            if len(Q)==len(P):
                return Q
            P=Q
    def label(P):
        P=refine(P)
        if len(P)==n:
            L=[p.bit_length()-1 for p in P]
            return tuple(sum(1<<j for j in range(i) if H[u]>>L[j]&1) for i,u in enumerate(L))
        _,i=min((p.bit_count(),i) for i,p in enumerate(P) if p&(p-1))
        p=P[i]
        res=None
        used=[]
        for v in bits(p):
            if any(not ((H[v]^H[u]) & ~((1<<v)|(1<<u))) for u in used):
                continue
            used.append(v)
            b=1<<v
            k=label(P[:i]+[b,p^b]+P[i+1:])
            if res is None or k<res:
                res=k
        return res
    return label([(1<<n)-1])

@lru_cache(None)
def sizefilter(n,d):
    return sum(1<<sum(1<<i for i in C) for k in range(1,min(n,d)+1) for C in combinations(range(n),k))

def children(H,d):
    n=len(H)
    allowed=sizefilter(n,d) & extensions(H)
    from search import truth
    _,yes=truth(n)
    for i,a in enumerate(H):
        if a.bit_count()>=d:
            allowed &= ~yes[i]
    for a in bits(allowed):
        yield add(H,a)
'''
with (work/"augment.py").open("x") as f:
    f.write(src)
from augment import canon, children
print("Canonical labelling packages:", {t:find_spec(t) is not None for t in ("igraph","pynauty","rdkit")}, flush=True)

def screen(H,delta):
    n=len(H)
    types=[]
    for A in bits(extensions(H,leaf=True)):
        if not A or A.bit_count()>=delta or any(H[i].bit_count()>=delta for i in bits(A)):
            continue
        types.append((A,game(add(H,A),n,2)[:2]))
    return Counter(t for _,t in types)

t0=time.monotonic()
for d in (3,4):
    level=[(0,)]
    for n in range(1,15):
        if n>=10 or d==3:
            print("degree bound, order, connected P6-free isoclasses:",d,n,len(level),flush=True)
        if n in (13,14):
            hard=[H for H in level if game(H,n,2)[0]=="fixed"]
            with (work/f"hard-{d}-{n}.pkl").open("wb") as f:
                pickle.dump(hard,f)
            print("Two-cop-resistant isoclasses:",len(hard),flush=True)
            for delta in ((7,8) if n==13 else (7,)):
                hist=Counter()
                for H in hard:
                    hist[tuple(sorted(screen(H,delta).items()))]+=1
                print("order/outer cap; single-entrance outcome histograms:",n,delta,hist,flush=True)
        if n==14 or not level:
            break
        nxt={}
        for i,H in enumerate(level):
            for J in children(H,d):
                k=canon(J)
                if k not in nxt:
                    nxt[k]=J
            if i%16==0 and time.monotonic()-t0>235:
                with (work/f"frontier-{d}-{n}.pkl").open("wb") as f:
                    pickle.dump((level,i+1,nxt),f)
                print("Saved partial augmentation: degree bound/order/processed/total/children:",d,n,i+1,len(level),len(nxt),flush=True)
                break
        else:
            level=list(nxt.values())
            continue
        break
    if time.monotonic()-t0>235:
        break
```
