```python
import os, tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="ico_faces_"))
print("workspace:", work, flush=True)
src = r'''
import itertools as it
import numpy as np
import networkx as nx
from collections import defaultdict, Counter

a = lambda i: 1+i%5
b = lambda i: 6+i%5
E = [(0,a(i)) for i in range(5)] + [(a(i),a(i+1)) for i in range(5)] + [(11,b(i)) for i in range(5)] + [(b(i),b(i+1)) for i in range(5)] + [(a(i),b(i)) for i in range(5)] + [(a(i+1),b(i)) for i in range(5)]
G = nx.Graph(E)
idx = {tuple(sorted(e)):i for i,e in enumerate(E)}
edgeid = lambda u,v: idx[tuple(sorted((u,v)))]
perms = np.array([[edgeid(p[u],p[v]) for u,v in E] for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
assert len(perms)==120 and nx.check_planarity(G)[0]
faces = []
for i in range(5):
    faces += [(0,a(i),a(i+1)), (a(i),a(i+1),b(i)), (a(i+1),b(i),b(i+1)), (11,b(i),b(i+1))]
faceids = np.array([[edgeid(f[j],f[j-1]) for j in range(3)] for f in faces])
assert np.all(np.bincount(faceids.ravel())==2)

def cycles(r):
    result=[]
    def visit(path):
        u=path[-1]
        if len(path)==r:
            if G.has_edge(u,path[0]) and path[1]<u:
                result.append([edgeid(path[j],path[j-1]) for j in range(r)])
            return
        for v in G[u]:
            if v>path[0] and v not in path:
                visit(path+[v])
    for u in G:
        visit([u])
    return np.array(result)

def enumerate_k(k):
    g=2*k+3
    stars=defaultdict(list)
    for t in it.product(range(1,g-1),repeat=5):
        if all(t[i]+t[i-1]<g for i in range(5)):
            stars[sum(t)].append(t)
    bases={s:np.array(z,dtype=np.int16) for s,z in stars.items()}
    w=8**np.arange(9,-1,-1,dtype=np.int64)
    def canonical(R):
        original=[R[:,j:j+10]@w for j in (0,10,20)]
        ok=np.ones(len(R),bool)
        for p in perms:
            if not ok.any(): break
            if np.array_equal(p,np.arange(30)): continue
            h=R[:,p[:10]]@w
            ok &= h>=original[0]
            ties=np.flatnonzero(ok & (h==original[0]))
            if len(ties):
                h=R[ties[:,None],p[10:20]]@w
                ok[ties[h<original[1][ties]]]=False
                ties=ties[h==original[1][ties]]
                if len(ties):
                    ok[ties] &= R[ties[:,None],p[20:]]@w>=original[2][ties]
        return R[ok]
    keep=[]
    labeled=0
    for s,stars_s in stars.items():
        bot=bases[s]
        bp=bot+np.roll(bot,-1,axis=1)
        for t in stars_s:
            orbit={z[i:]+z[:i] for z in (t,t[::-1]) for i in range(5)}
            if t!=min(orbit): continue
            top=np.array(t,dtype=np.int16)
            tp=top+np.roll(top,-1)
            # X_i+Y_i=tp_i; Y_i+X_{i+1}=bp_i.
            d=bp-tp
            pref=np.column_stack((np.zeros(len(bot),np.int16),np.cumsum(d[:,:4],axis=1,dtype=np.int16)))
            lo=1-pref.min(axis=1)
            hi=(tp-1-pref).min(axis=1)
            rr,jj=np.where((lo[:,None]<=np.arange(1,g-1)) & (np.arange(1,g-1)<=hi[:,None]))
            if not len(rr): continue
            x=pref[rr]+jj[:,None]+1
            tiled=lambda z:np.broadcast_to(z,(len(rr),5))
            R=np.hstack((tiled(top),tiled(g-tp),bot[rr],g-bp[rr],x,tp-x)).astype(np.uint8)
            labeled+=len(R)*len(orbit)
            H=canonical(R)
            if len(H): keep.append(H)
    allrows=np.vstack(keep)
    assert np.all(allrows[:,faceids].sum(axis=2)==g)
    assert np.all((allrows>=1)&(allrows<=g-2))
    def orbit_sizes(rows):
        totals=np.zeros(len(rows),np.int16)
        for p in perms: totals+=np.all(rows==rows[:,p],axis=1)
        assert np.all(120%totals==0)
        return 120//totals
    sizes=orbit_sizes(allrows)
    assert int(sizes.sum())==labeled
    ok=np.ones(len(allrows),bool)
    stats=[]
    # Every facial sum is odd, so every cycle has the same parity
    # before and after subdivision (sum the enclosed face boundaries).
    for r in range(3,g,2):
        C=cycles(r)
        for c in C:
            ok &= allrows[:,c].sum(axis=1)<256  # sums fit in one byte
            ok &= np.sum(allrows[:,c],axis=1,dtype=np.uint8)>=g
        stats.append((r,len(C),int(ok.sum()),int(sizes[ok].sum())))
    print("k, labeled, orbits, (cycle size, number of cycles, surviving orbits, surviving labeled):",k,labeled,len(allrows),stats,flush=True)
    return allrows[ok],sizes[ok]
'''
(work/"ico.py").write_text(src)
sys.path.insert(0,str(work))
import ico
import numpy as np
R,M=ico.enumerate_k(2)
np.savez_compressed(work/"k2.npz",R=R,M=M)
print("eligible orbit sizes:", dict(zip(*[z.tolist() for z in np.unique(M,return_counts=True)])))
```
