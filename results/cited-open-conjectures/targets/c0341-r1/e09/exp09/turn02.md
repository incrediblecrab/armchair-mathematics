```python
from pathlib import Path
import sys
work = Path("/tmp/pentaseam-f4t_sl4a")
sys.path.insert(0, str(work))
src = r'''
from core import *
from pathlib import Path
import pickle

P = Path(__file__).parent
raw = (P/"disks.bin").read_bytes()
disks = [raw[i:i+25] for i in range(0,len(raw),25)]
groups = defaultdict(list)
for a in disks:
    groups[a[:5]].append(a)

# Check the path-extension relation from powers of the disjointness graph.
colors = [sum(1<<j for j in c) for c in combinations(range(5),2)]
adj = np.array([[int(not(a&b)) for b in colors] for a in colors])
powers = [np.linalg.matrix_power(adj,j)>0 for j in range(7)]
allowed = [powers[x] & powers[7-x] for x in (2,4,6)]
assert all({(a&b).bit_count() for i,a in enumerate(colors) for j,b in enumerate(colors)
            if M[i,j]} == want for M,want in zip(allowed,({1,2},{0,1},{0})))
N = [[sum(1<<j for j,ok in enumerate(row) if ok) for row in M] for M in allowed]
bits = [tuple(i for i in range(10) if d>>i&1) for d in range(1024)]
U = [[0]*1024 for _ in N]
for t in range(3):
    for d in range(1,1024):
        b = d&-d
        U[t][d] = N[t][b.bit_length()-1] | U[t][d-b]

from itertools import permutations
pal = tuple(tuple(colors.index(sum(1<<p[j] for j in range(5) if a>>j&1)) for a in colors)
            for p in permutations(range(5)))
def seamstates(sig):
    def rec(pre,stabilizer):
        i=len(pre)
        if i==5:
            if N[sig[4]][pre[-1]]>>pre[0]&1:
                yield pre
            return
        dom=1023 if not i else N[sig[i-1]][pre[-1]]
        for a in bits[dom]:
            if any(p[a]<a for p in stabilizer):
                continue
            yield from rec(pre+(a,),tuple(p for p in stabilizer if p[a]==a))
    return list(rec((),pal))

def extends(d,s):
    ring = d[5:10]
    init = [N[d[10+i]][s[i]] & N[d[15+i]][s[(i+1)%5]] for i in range(5)]
    if not all(init): return False
    for p in range(10):
        dom=[x & N[t][p] for x,t in zip(init,d[20:])]
        if not all(dom): continue
        j=min(range(5), key=lambda i:dom[i].bit_count())
        for a in bits[dom[j]]:
            q=1<<a
            for step in range(1,5):
                i=(j+step)%5
                q=U[ring[(i-1)%5]][q] & dom[i]
                if not q: break
            if q & N[ring[(j-1)%5]][a]: return True
    return False

R = {edge(glue(u),glue(v)):i for i,(u,v) in enumerate(E)}
cross = [c for c in WC if not all(e in ix for e in c) and not all(e in R for e in c)]
def compatible(ds):
    X=np.frombuffer(b''.join(ds),dtype=np.uint8).reshape(-1,25)
    sm=np.array([2,3,1],np.int16)[X]
    gap=np.array([3,1,5],np.int16)[X]
    G=np.ones((len(ds),len(ds)),dtype=bool)
    for c in cross:
        left=[ix[e] for e in c if e in ix]
        right=[R[e] for e in c if e not in ix]
        h=sm[:,left].sum(axis=1)[:,None]+sm[:,right].sum(axis=1)
        g=np.minimum(gap[:,left].min(axis=1)[:,None],gap[:,right].min(axis=1))
        G &= h+(1-h%2)*g>=7
    assert np.array_equal(G,G.T)
    return G

def main():
    stats=Counter()
    unresolved=[]
    repdata={}
    print("Crossing cycles:",dict(Counter(map(len,cross))),flush=True)
    for sig in sorted({sigcanon(s) for s in groups}):
        ds=groups[sig]
        nsig=sum(sigcanon(s)==sig for s in groups)
        states=seamstates(sig)
        tables=[sum(1<<i for i,s in enumerate(states) if extends(d,s)) for d in ds]
        G=compatible(ds)
        # One matching orbit means both disks have an actual five-color palette
        # giving identical counts on all 32 seam subsets, not just overlaps.
        F=np.array([[bool(a&b) for b in tables] for a in tables],dtype=bool)
        ij=np.argwhere(G & ~F)
        for i,j in ij:
            if i<=j: unresolved.append((ds[i],ds[j]))
        n=int(G.sum()); u=len(ij)
        stats.update(pairs=nsig*len(ds)**2,eligible=nsig*n,actual=nsig*(n-u),
                     unresolved=nsig*u)
        repdata[sig]=(ds,states,tables)
        print(''.join(str(2*t+2) for t in sig),'orbits',len(states),
              'distinct tables',len(set(tables)),'min extension orbits',min(x.bit_count() for x in tables),
              'eligible/ordered',n,'not (5:2)',u,flush=True)
    with (P/'tabs.pkl').open('wb') as f: pickle.dump((repdata,unresolved),f)
    print("TOTAL ordered labeled:",dict(stats),"unresolved reps before stabilizer:",len(unresolved))
    if unresolved: print("first unresolved:",*[list(d) for d in unresolved[0]])
if __name__=="__main__": main()
'''
(work/"match.py").write_text(src)
import runpy
runpy.run_path(str(work/"match.py"),run_name="__main__")
```
