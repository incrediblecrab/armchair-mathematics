```python
from pathlib import Path
import sys
work = Path("/tmp/symp6-cr9qr7g_")
(work / "games.py").write_text(r'''
import itertools as it
import numpy as np
from pathlib import Path
from functools import reduce

work = Path(__file__).parent
P = np.load(work / "paths.npy", mmap_mode="r")
V = range(1,64)
ALL = (1<<63)-1
def bit(p): return 1<<(p-1)
def mask(ps): return sum(bit(p) for p in ps)
def pts(m):
    while m:
        b = m & -m
        yield b.bit_length()
        m ^= b
def pair(p,q): return (((((p&21)<<1)|((p&42)>>1)) & q).bit_count() & 1)
N = [0]+[mask(q for q in V if pair(p,q)) for p in V]
def prepare(S, U=ALL, table=P):
    S,U = int(S),int(U)
    R = table[(table & np.uint64(ALL^U)) == 0] & np.uint64(ALL^S)
    assert not np.any(R==0)
    tail = R & (R-np.uint64(1))
    singles = int(np.bitwise_or.reduce(R[tail==0],initial=np.uint64(0)))
    U &= ~singles
    R = np.unique(R[(R & np.uint64(singles))==0])
    tail = R & (R-np.uint64(1))
    twos = R[(tail & (tail-np.uint64(1)))==0]
    adj = [a & U for a in N]
    for f in twos:
        a,b = pts(int(f))
        adj[a] &= ~bit(b)
        adj[b] &= ~bit(a)
    return U,R,adj

def greedy(S,U,R,rng):
    extra = 0
    for p in rng.permutation(list(pts(U & ~S))):
        test = extra | bit(int(p))
        if not np.any((R & np.uint64(ALL^test)) == 0):
            extra = test
    return S|extra

# Cop vertices are indices in coploc, robber vertices 0,...,len(closed)-1.
# closed includes a pass; inter pairs disallowed by an obstruction can be
# removed from robber movement but never from legal moves on selected points.
def W3(coploc, closed, root):
    n,m = len(coploc),len(closed)
    moves = [[j for j,q in enumerate(coploc) if (closed[p]>>q)&1] for p in coploc]
    safe = np.array([((1<<m)-1)^closed[p] for p in coploc],dtype=np.uint64)
    w = safe[:,None,None] & safe[None,:,None] & safe[None,None,:]
    rows = tuple(np.array(a) for a in zip(*it.combinations_with_replacement(range(n),3)))
    lookup = np.zeros(((m+7)//8,256),dtype=np.uint64)
    for i,arr in enumerate(lookup):
        for j in range(1,256):
            b = j & -j
            t = 8*i+b.bit_length()-1
            arr[j] = arr[j-b] | np.uint64(closed[t] if t<m else 0)
    def summary(w):
        h = w[rows]
        return (int(np.count_nonzero(h)),sum(int(t).bit_count() for t in h),
                int(bool(int(w[root[:3]]) & (1<<root[3]))))
    history=[summary(w)]
    while history[-1][0]:
        d = np.zeros_like(w)
        for i,arr in enumerate(lookup):
            d |= arr[((w>>(8*i)) & 255).astype(np.uint8)]
        for axis in range(3):
            a = np.moveaxis(d,axis,0)
            out = np.empty_like(a)
            for i,nb in enumerate(moves):
                out[i] = np.bitwise_and.reduce(a[nb],axis=0)
            d = np.moveaxis(out,0,axis)
        new = w & d
        if np.array_equal(new,w): break
        w = new
        history.append(summary(w))
    return history

def game(S,U,adj,root):
    points=list(pts(U)); ids={p:i for i,p in enumerate(points)}
    cops=list(pts(S))
    closed=[(1<<ids[p]) | sum(1<<ids[q] for q in pts(adj[p]&U)) for p in points]
    rt=tuple(cops.index(p) for p in root[:3])+(ids[root[3]],)
    return W3([ids[p] for p in cops],closed,rt)

def roots():
    cy=np.load(work / "cycle.npz")
    cycle = [(42,int(cy["base"])|bit(int(p))|bit(int(q)),(10,4,8,18),1)
             for p,q in cy["mixed"]]
    E=[18,19,22,23,26,27,30,31,2,3,6,7,10,11,14,15]
    reps={}
    for i,r,c,_ in np.load(work/"split.npy").tolist():
        S=mask([16,32,33,r]+[p for j,p in enumerate(E) if c>>j&1])
        reps[(i,r,S)]=1
    split=[]
    trans=[[0]+[p^(w if pair(p,w) else 0) for p in V]
           for w in range(1,16) if not pair(1,w)]
    while reps:
        rep=min(reps); stack=[rep]; del reps[rep]; size=0
        while stack:
            i,r,S=stack.pop();size+=1
            for t in trans:
                key=(i,t[r],mask(t[p] for p in pts(S)))
                if key in reps:
                    del reps[key]; stack.append(key)
        i,r,S=rep
        split.append((i,S,(16,32,33,r),size))
    return cycle+split
''')
sys.path.insert(0,str(work))
from games import *
from collections import Counter
import json
rng=np.random.default_rng(20261204)
cases=roots()
print("root representatives by kind (42 denotes cycle):",Counter(t for t,*_ in cases),
      "weighted:",{t:sum(s for k,_,_,s in cases if k==t) for t in (42,5,4)},flush=True)
stats=Counter(); order={}; archive=[]; survivors=[]
for t,S,root,weight in cases:
    U,R,adj=prepare(S)
    G=greedy(S,U,R,rng)
    hs=game(S,S,N,root)
    hg=game(G,G,N,root)
    hu=game(S,U,adj,root)
    for which,h in [('seed',hs),('greedy',hg),('union',hu)]:
        key=(t,which)
        stats[key,'fixed_nonempty']+=bool(h[-1][0])
        stats[key,'root_survives']+=h[-1][2]
        stats[key,'tested']+=1
        stats[key,'max_deletions']=max(stats[key,'max_deletions'],len(h)-1)
    order.setdefault(t,[]).append((G.bit_count(),U.bit_count()))
    archive.append((t,S,root,weight,U,G,hs,hg,hu))
    if hg[-1][0] or hu[-1][0]:
        survivors.append((t,list(pts(S)),list(pts(G)),hu[-1],hg[-1]))
(work/"phase2.json").write_text(json.dumps(archive))
for t in (42,5,4):
    print("kind",t,"greedy and union order ranges",
          [(min(a),max(a)) for a in zip(*order[t])])
    for which in ['seed','greedy','union']:
        print(which, {k:stats[(t,which),k] for k in
                      ['tested','fixed_nonempty','root_survives','max_deletions']})
print("first nonempty relaxed or exact example:",survivors[:1])
```
