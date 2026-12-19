```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
import numpy as np
import networkx as nx

def edge(u, v):
    return tuple(sorted((u, v)))

# Edge order: seam ring, inner ring, two sets of spokes, pole spokes.
E = ([edge(i, (i+1)%5) for i in range(5)]
     + [edge(5+i, 5+(i+1)%5) for i in range(5)]
     + [edge(i, 5+i) for i in range(5)]
     + [edge((i+1)%5, 5+i) for i in range(5)]
     + [edge(5+i, 10) for i in range(5)])
ix = {e:i for i,e in enumerate(E)}
disk = nx.Graph(E)
ico = disk.copy()
ico.add_edges_from((11,i) for i in range(5))
glue = lambda v: v if v < 5 else v+6
rx = {edge(glue(u),glue(v)):i for i,(u,v) in enumerate(E)}
whole = nx.Graph(list(ix)+list(rx))
assert (len(whole),whole.number_of_edges()) == (17,45) and nx.check_planarity(whole)[0]

def cycles(G):
    out = []
    for s in G:
        def dfs(p):
            for v in G[p[-1]]:
                if v == s and len(p)>=3 and p[1]<p[-1]:
                    out.append(tuple(edge(a,b) for a,b in zip(p,p[1:]+[s])))
                elif len(p)<5 and v>s and v not in p:
                    dfs(p+[v])
        dfs([s])
    return out

DC = [tuple(ix[e] for e in c) for c in cycles(disk)]
cross = [c for c in cycles(whole) if not all(e in ix for e in c) and not all(e in rx for e in c)]
sm, gap = np.array([2,3,1]), np.array([3,1,5])
bad = {}
for n in (3,4,5):
    rows = np.array(list(product(range(3),repeat=n)))
    h = sm[rows].sum(axis=1)
    bad[n] = h + (1-h%2)*gap[rows].min(axis=1) < 7

def local(A):
    ok = np.ones(len(A),dtype=bool)
    for c in DC:
        key=A[:,c[0]].astype(np.int16)
        for j in c[1:]:
            key=3*key+A[:,j]
        ok &= ~bad[len(c)][key]
    return ok

def together(ds):
    X=np.frombuffer(b''.join(ds),dtype=np.uint8).reshape(-1,25)
    S,D=sm[X],gap[X]
    G=np.ones((len(ds),len(ds)),dtype=bool)
    for c in cross:
        left=[ix[e] for e in c if e in ix]
        right=[rx[e] for e in c if e not in ix]
        h=S[:,left].sum(axis=1)[:,None]+S[:,right].sum(axis=1)
        g=np.minimum(D[:,left].min(axis=1)[:,None],D[:,right].min(axis=1))
        G &= h+(1-h%2)*g>=7
    assert np.array_equal(G,G.T)
    return G

perms=[]
for sign,r in product((1,-1),range(5)):
    def f(v):
        if v<5: return (r+sign*v)%5
        if v<10: return 5+(r+sign*(v-5)-(sign==-1))%5
        return 10
    perms.append(tuple(ix[edge(f(u),f(v))] for u,v in E))
def canon(s):
    return min(bytes(s[j] for j in p[:5]) for p in perms)

disks=set()
for p in range(12):
    dist=nx.single_source_shortest_path_length(ico,p)
    q=max(dist,key=dist.get)
    if p>q: continue
    rings=[set(ico[p]),set(ico[q])]
    a=np.array([0 if any(u in r and v in r for r in rings) else 2 for u,v in E],dtype=np.uint8)
    parts=[a.reshape(1,-1)]
    for d in (1,2,3):
        idx=np.array(list(combinations(range(25),d)))
        for delta in product((1,2),repeat=d):
            m=np.tile(a,(len(idx),1))
            m[np.arange(len(idx))[:,None],idx]=(a[idx]+delta)%3
            parts.append(m)
    A=np.vstack(parts)
    disks.update(map(bytes,A[local(A)]))
groups=defaultdict(list)
for d in sorted(disks):
    groups[d[:5]].append(d)
mult=Counter(map(canon,groups))
assert len(disks)==5706 and sum(len(ds)**2 for ds in groups.values())==1406956

C=[sum(1<<j for j in c) for c in combinations(range(5),2)]
adj=np.array([[int(not(a&b)) for b in C] for a in C])
powers=[np.linalg.matrix_power(adj,j)>0 for j in range(7)]
allowed=[powers[x]&powers[7-x] for x in (2,4,6)]
for M,want in zip(allowed,({1,2},{0,1},{0})):
    assert all(bool(M[i,j])==((a&b).bit_count() in want)
               for i,a in enumerate(C) for j,b in enumerate(C))
N=[[sum(1<<j for j,ok in enumerate(row) if ok) for row in M] for M in allowed]
bits=[tuple(i for i in range(10) if d>>i&1) for d in range(1024)]
U=[[0]*1024 for _ in N]
for t in range(3):
    for d in range(1,1024):
        b=d&-d
        U[t][d]=N[t][b.bit_length()-1]|U[t][d-b]
pal=tuple(tuple(C.index(sum(1<<p[j] for j in range(5) if a>>j&1)) for a in C)
          for p in permutations(range(5)))

def states(sig):
    def rec(pre,stab):
        i=len(pre)
        if i==5:
            if N[sig[4]][pre[-1]]>>pre[0]&1:
                yield pre
            return
        dom=1023 if not i else N[sig[i-1]][pre[-1]]
        for a in bits[dom]:
            if all(p[a]>=a for p in stab):
                yield from rec(pre+(a,),tuple(p for p in stab if p[a]==a))
    return list(rec((),pal))

def extends(d,s):
    init=[N[d[10+i]][s[i]] & N[d[15+i]][s[(i+1)%5]] for i in range(5)]
    if not all(init): return False
    for p in range(10):
        dom=[x & N[t][p] for x,t in zip(init,d[20:])]
        if not all(dom): continue
        j=min(range(5),key=lambda i:dom[i].bit_count())
        for a in bits[dom[j]]:
            q=1<<a
            for step in range(1,5):
                i=(j+step)%5
                q=U[d[5+(i-1)%5]][q] & dom[i]
                if not q: break
            if q & N[d[5+(j-1)%5]][a]: return True
    return False

def witness(d,s):
    for p in range(10):
        dom=[bits[N[d[10+i]][s[i]] & N[d[15+i]][s[(i+1)%5]] & N[d[20+i]][p]] for i in range(5)]
        for inner in product(*dom):
            a=s+inner+(p,)
            if all(N[t][a[u]]>>a[v]&1 for t,(u,v) in zip(d,E)):
                return [C[i] for i in a]
    raise AssertionError("extension not reconstructed")

def types(d): return ''.join(str(2*t+2) for t in d)
stats=Counter()
pending=[]
best=None
print("Crossing cycles by length:",dict(Counter(map(len,cross))),flush=True)
print("sig, oriented disks, seam orbits, distinct extension tables, eligible ordered, no integral match, min common orbits",flush=True)
for sig,norient in sorted(mult.items()):
    ds=groups[sig]
    ss=states(sig)
    tabs=[sum(1<<j for j,s in enumerate(ss) if extends(d,s)) for d in ds]
    G=together(ds)
    uniq=list(dict.fromkeys(tabs))
    index={t:i for i,t in enumerate(uniq)}
    ids=np.array([index[t] for t in tabs])
    common=np.array([[(t&r).bit_count() for r in uniq] for t in uniq],dtype=np.int32)[ids[:,None],ids]
    fail=G & (common==0)
    n=int(G.sum()); u=int(fail.sum())
    stats.update(before=norient*len(ds)**2,eligible=norient*n,integral=norient*(n-u),
                 unresolved=norient*u,ineligible_without_match=norient*int((~G & (common==0)).sum()))
    for i,j in np.argwhere(np.triu(fail)):
        if len(pending)<10: pending.append((types(ds[i]),types(ds[j])))
    good=np.triu(G & (common>0),k=1)
    if good.any():
        z=int(common[good].min())
        if best is None or z<best[0]:
            i,j=np.argwhere(good & (common==z))[0]
            m=tabs[i]&tabs[j]
            s=ss[(m&-m).bit_length()-1]
            best=(z,ds[i],ds[j],witness(ds[i],s),witness(ds[j],s))
    print(types(sig),len(ds),len(ss),len(uniq),n,u,int(common[G].min()) if n else '-',flush=True)
print("TOTAL ordered labeled:",dict(stats))
if pending: print("First unresolved disk pairs (even lengths in E order):",pending)
if best:
    z,d,e,a,b=best
    print("Most constrained matched distinct pair:",z,types(d),types(e))
    print("Disk terminal color bitmasks, vertex order 0..10:",a,b)
    for diskcolors in (a,b):
        masks=[sum(1<<i for i,m in enumerate(diskcolors) if m>>c&1) for c in range(5)]
        print("Five unit-mass disk subsets and seam projections:",masks,[m&31 for m in masks])
```
