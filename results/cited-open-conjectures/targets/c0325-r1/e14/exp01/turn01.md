```python
from pathlib import Path
import tempfile
w = Path(tempfile.mkdtemp(prefix="twelve_secants_"))
src = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
import pickle
from pathlib import Path
import networkx as nx
W=Path(__file__).parent
def partitions(n, cap):
    if not n:
        yield ()
    for a in range(min(n,cap),0,-1):
        for s in partitions(n-a,a):
            yield (a,)+s
def bits(m):
    return [i for i in range(9) if m>>i&1]
def mask(s):
    return sum(1<<i for i in s)
def iso_rep(groups,T,seen):
    # Colored incidence graph: the 8 points, the p-pencil groups, and the triples.
    N=8+len(groups)+len(T)
    adj=[[] for _ in range(N)]
    for j,m in enumerate(groups+T,8):
        for i in bits(m):
            adj[i].append(j); adj[j].append(i)
    col=[0]*8+[1]*len(groups)+[2]*len(T)
    for it in range(N):
        sig=[(col[i],tuple(sorted(col[j] for j in a))) for i,a in enumerate(adj)]
        lut={s:k for k,s in enumerate(sorted(set(sig)))}
        c=[lut[s] for s in sig]
        if len(set(c))==len(set(col)):
            break
        col=c
    key=tuple(sorted(sig))
    G=nx.Graph()
    G.add_nodes_from((i,{'c':c[i]}) for i in range(N))
    G.add_edges_from((i,j) for i in range(8) for j in adj[i])
    bag=seen[key]
    if any(nx.is_isomorphic(G,H,node_match=lambda a,b:a['c']==b['c']) for H in bag):
        return False
    bag.append(G)
    return True
def redtypes():
    for sizes in partitions(8,8):
        two=sum(comb(a,2) for a in sizes)
        if two>16 or two%2: continue
        k=(16-two)//2
        groups=[]; i=0
        for a in sizes:
            groups.append(((1<<a)-1)<<i); i+=a
        groups=tuple(groups)
        candidates=[mask(t) for t in combinations(range(8),3)
                    if all((mask(t)&g).bit_count()<=1 for g in groups)]
        lev=[()]
        for j in range(k):
            seen=defaultdict(list); nxt=[]
            for T in lev:
                for t in candidates:
                    if any((u&t).bit_count()>=2 for u in T): continue
                    v=tuple(sorted(T+(t,)))
                    if iso_rep(groups,v,seen): nxt.append(v)
            lev=nxt
        for T in lev:
            longlines=[256|g for g in groups]+list(T)
            lines=longlines+[mask((a,b)) for a,b in combinations(range(8),2)
                              if not any((l&mask((a,b)))==mask((a,b)) for l in longlines)]
            assert sum(l<256 for l in lines)==12
            yield tuple(sorted(lines))
def plan(lines):
    @lru_cache(None)
    def opt(s):
        if s==511: return 0,()
        best=None
        for i in bits(511^s):
            d=sum(bool(l>>i&1) and (l&s).bit_count()>=2 for l in lines)
            a,rest=opt(s|1<<i)
            cand=(max(0,2-d)+a,(i,)+rest)
            if best is None or cand<best: best=cand
        return best
    choices=[]
    for f in combinations(range(9),4):
        s=mask(f)
        if all((l&s).bit_count()<3 for l in lines):
            a,rest=opt(s)
            choices.append((a,f+rest))
    return min(choices)
if __name__=="__main__":
    data=[(L,plan(L)) for L in redtypes()]
    pickle.dump(data,open(W/"red.pkl","wb"))
    print("marked red types",len(data))
    hist=defaultdict(Counter)
    for L,(d,_) in data:
        hist[tuple(sorted((l.bit_count()-1 for l in L if l&256),reverse=True))][d]+=1
    for s,h in sorted(hist.items()): print(s,dict(sorted(h.items())))
    print("construction parameter counts",sorted(Counter(d for L,(d,_) in data).items()))
'''
(w/"red.py").write_text(src)
print("workspace",w,flush=True)
import subprocess,sys
subprocess.run([sys.executable,str(w/"red.py")],check=True)
```
