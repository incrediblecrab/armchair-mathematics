```python
from pathlib import Path
import sys
import numpy as np

work = Path.cwd()
sys.path.insert(0, str(work))
module = work / "rung6_exp.py"
print("previous module persisted:", module.is_file(), flush=True)
if not module.is_file():
    module.write_text(r'''
import itertools as it
import numpy as np
from functools import lru_cache

I = tuple(range(6))
pairs = tuple(it.combinations(I, 2))
perms = tuple(it.permutations(I))

@lru_cache(None)
def universe():
    ds = np.array([4*a+b for a in range(4) for b in range(4) if a!=b],np.uint32)
    k = np.arange(12**5,dtype=np.uint32)
    raw = np.ones_like(k)
    for i in range(1,6):
        raw |= ds[k%12] << (4*i)
        k //= 12
    def move(r,p):
        m = np.array([4*p[d//4]+p[d%4] for d in range(16)],np.uint32)
        t = np.zeros_like(r)
        for i in I:
            t |= m[(r>>(4*i))&15] << (4*i)
        return t
    raw = np.sort(raw[raw<=move(raw,(0,1,3,2))])
    assert len(raw)==(12**6+6*2**6)//24
    lut = np.full(1<<24,-1,np.int32)
    for p in it.permutations(range(4)):
        lut[move(raw,p)] = np.arange(len(raw),dtype=np.int32)
    return raw,lut

def action(idx,p=I,reverse=False):
    raw,lut = universe()
    r = raw[idx]
    t = np.zeros_like(r)
    for i,j in enumerate(p):
        d = (r>>(4*j))&15
        if reverse:
            d = ((d&3)<<2)|(d>>2)
        t |= d << (4*i)
    return lut[t]

def shore(kind):
    if kind=='P':
        n,h = 5,0
        e = [(i,(i+1)%5) for i in range(5)]
        ports = list(range(5))
    else:
        n,h = 9,(8 if kind=='K23' else 4)
        e = [(0,1)]
        for x,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
            e += [(a,x),(x,b)]
        ports = list(range(4,9))
    return n+3,e+[(h,n),(n,n+1),(n+1,n+2),(n+2,n)],tuple([v for v in ports if v!=h]+[n+1,n+2]),(n,n+1,n+2)

def open_table(n,e,ports,tri):
    raw,lut = universe()
    adj = [[] for _ in range(n)]
    for v,w in e:
        adj[v].append(w)
        adj[w].append(v)
    assert len(set(ports))==6 and all(len(adj[v])==3-(v in ports) for v in range(n))
    c = [-1]*n
    for v,z in zip(tri,range(3)):
        c[v] = z
    out = np.zeros(len(raw),bool)
    full = 0
    def dfs():
        nonlocal full
        if -1 not in c:
            assert all(len(adj[v])==2 or len({c[w] for w in adj[v]})==2 for v in range(n))
            full += 1
            r = np.zeros(1,np.uint32)
            for i,v in enumerate(ports):
                b,d = (c[w] for w in adj[v])
                ext = [z for z in range(4) if z!=c[v] and len({b,d,z})==2]
                assert len(ext)==2
                r = np.concatenate([r | np.uint32((4*c[v]+z)<<(4*i)) for z in ext])
            ids = lut[r]
            assert min(ids)>=0
            out[ids]=True
            return
        v = max((u for u in range(n) if c[u]<0),key=lambda u:(sum(c[w]>=0 for w in adj[u]),len(adj[u]),-u))
        for z in range(4):
            if any(c[w]==z for w in adj[v]):
                continue
            c[v]=z
            if all(len(adj[w])<3 or any(c[t]<0 for t in adj[w]) or len({c[t] for t in adj[w]})==2 for w in adj[v]):
                dfs()
            c[v]=-1
    dfs()
    return out,full

@lru_cache(None)
def transitions(pair):
    raw,lut=universe()
    i,j=pair
    u,v=(raw>>(4*i))&15,(raw>>(4*j))&15
    a,b,c,d=u>>2,u&3,v>>2,v&3
    clear=np.uint32(0xffffff ^ ((15<<(4*i))|(15<<(4*j))))
    src,dst=[],[]
    def two(x,y,z):
        return ((x==y).astype(np.int8)+(x==z)+(y==z))==1
    for x,y in it.product(range(4),repeat=2):
        ok=(b!=d)&(x!=b)&(y!=d)&two(a,d,x)&two(c,b,y)
        s=np.flatnonzero(ok).astype(np.int32)
        t=(raw[s]&clear)|((4*b[s]+x)<<(4*i))|((4*d[s]+y)<<(4*j))
        src.append(s)
        dst.append(lut[t])
    return np.concatenate(src),np.concatenate(dst)

def rung(T,pair):
    s,d=transitions(pair)
    U=np.zeros_like(T)
    U[d[T[s]]]=True
    return U
''')

import rung6_exp as m
raw,lut=m.universe()
print("proper directed six-port orbits:",len(raw),flush=True)
kinds = ('P','K02','K23')
tables={}
for kind in kinds:
    n,e,ports,tri=m.shore(kind)
    T,full=m.open_table(n,e,ports,tri)
    tables[kind]=T
    np.save(work/('rung6_'+kind+'.npy'),T)
    sizes=[int(m.rung(T,p).sum()) for p in m.pairs]
    i,j=1,4
    q=list(ports)
    q[i],q[j]=n,n+1
    U,_=m.open_table(n+2,e+[(ports[i],n),(ports[j],n+1),(n,n+1)],q,tri)
    assert np.array_equal(U,m.rung(T,(i,j)))
    print(kind,"internal assignments",full,"table",int(T.sum()),"one-rung sizes",sizes,
          "expanded check passed",flush=True)

for b,R in tables.items():
    starts=np.flatnonzero(R)
    stats={a:[] for a in kinds}
    for p in m.perms:
        ids=m.action(starts,p,True)
        for a,L in tables.items():
            stats[a].append(int(L[ids].sum()))
    for a,counts in stats.items():
        print(a,b,"zero-rung orders failing / minimum overlap:",counts.count(0),min(counts),flush=True)
```
