```python
from pathlib import Path
from itertools import product
from functools import lru_cache
import numpy as np
import shutil

# Recheck pins in BOTH orientations. Reversing T_d(H) moves its starts
# by -d, hence reversing its sumset moves starts by -2d, not by -d.
@lru_cache(None)
def base(k):
    V=np.array([v for v in range(1<<k) if not v&(v>>1)&(v>>2)],np.int32)
    U=np.repeat(np.arange(4,dtype=np.int32),len(V))
    V=np.tile(V,4)
    ids=np.full(4<<k,-1,np.int32)
    ids[(U<<k)+V]=np.arange(len(U))
    E=[]
    for a,b in product(range(2),repeat=2):
        X,Y=2*U+a,2*V+b
        p=np.flatnonzero(((X&7)!=7)&((Y&7)!=7)).astype(np.int32)
        q=ids[((X[p]&3)<<k)+(Y[p]&((1<<k)-1))]
        E.append((p,q,X[p],Y[p],a,b))
    return len(V),E

def checkpin(f,side):
    ds=[(d,j if side=='H' else -j-d) for d in (1,2)
        for j in range(len(f)-d) if f[j]==f[j+d]=='1']
    if not ds:return False
    top=max(v for d,v in ds)
    n,E=base(max(2,max(top-v+d for d,v in ds)))
    P,Q,C=[],[],[]
    for p,q,x,y,a,b in E:
        ok=np.ones(len(p),bool)
        if a:
            for d,t in ds:
                r=top-t
                ok &= ((x&(1<<d))==0)|((y&(1<<r))==0)|((y&(1<<(r+d)))==0)
        P.append(p[ok]);Q.append(q[ok])
        C.append(np.full(ok.sum(),16*a+8*b-15 if side=='H' else 4*a+4*b-5,np.int32))
    P,Q,C=map(np.concatenate,(P,Q,C))
    z=np.zeros(n,np.int32)
    for it in range(64):
        zz=z.copy()
        np.maximum.at(zz,Q,z[P]+C)
        if np.array_equal(zz,z):
            assert (z[Q]>=z[P]+C).all()
            return True
        z=zz
    return False

rules={}
for side in ('H','S'):
    R=[]
    for n in range(2,13):
        for x in range((1<<(n-1))+1,1<<n,2):
            f=format(x,'b')
            if '111' in f or any(any(((x>>j)&v)==v for j in range(n-l+1))
                                 for l,v in R):
                continue
            if checkpin(f,side):R.append((n,x))
    rules[side]=[format(x,'b') for n,x in R]
    print(side,'independently certified masks',rules[side],flush=True)

print('compiler',shutil.which('g++'),'previous files persist?',Path('rowcert.py').exists(),flush=True)
Path('oriented_rules.txt').write_text(repr(rules))
# Count labelled H words using cyclic zero gaps. Fix a zero at 0, take
# the trace on suffix states, then undo the anchoring by multiplying by m/z.
def gap_counts(m,R):
    K=max(map(len,R))-1; mask=(1<<K)-1
    F=[int(f,2) for f in R]
    def step(v,b):
        x=2*v+b
        if any((x&f)==f for f in F):return -1
        return x&mask
    def gap(v,e):
        for b in [0]+[1]*(2-e):
            v=step(v,b)
            if v<0:break
        return v
    import networkx as nx
    G=nx.DiGraph()
    seen={0};todo=[0];tr={}
    while todo:
        v=todo.pop()
        tr[v]=[gap(v,e) for e in range(3)]
        for w in tr[v]:
            if w>=0:
                G.add_edge(v,w)
                if w not in seen:seen.add(w);todo.append(w)
    hs=list(range(5*m//8+1,2*m//3+1))
    D=max(2*m-3*h for h in hs)
    stride=2*m+1
    keep=(1<<(stride*(D+1)))-1
    ans={h:0 for h in hs}
    for comp in nx.strongly_connected_components(G):
        if len(comp)==1 and not any(G.has_edge(v,v) for v in comp):continue
        vs=sorted(comp);idx={v:i for i,v in enumerate(vs)}
        inc=[[] for _ in vs]
        for v in vs:
            for e,w in enumerate(tr[v]):
                if w in comp:inc[idx[w]].append((idx[v],stride*e))
        for j in range(len(vs)):
            a=[0]*len(vs);a[j]=1
            for z in range(1,m-min(hs)+1):
                a=[sum(a[p]<<b for p,b in I)&keep for I in inc]
                h=m-z
                if h in ans:
                    ans[h]+=(a[j]>>(stride*(2*m-3*h)))&((1<<stride)-1)
    for h in hs:
        assert (ans[h]*m)%(m-h)==0
    return [ans[h]*m//(m-h) for h in hs]
for m in (128,256):
    print(m,'corrected labelled H counts',gap_counts(m,rules['H']),flush=True)
```
