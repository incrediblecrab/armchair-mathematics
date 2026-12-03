```python
from pathlib import Path
import time

src = r'''
from six_core import *
from itertools import product

def deadid(D):
    T,F,s=D
    ids=np.flatnonzero((F==0) & np.all(T==np.arange(len(T))[:,None],axis=1))
    assert len(ids)==1,ids
    return int(ids[0])

# Compose synchronized binary relations. The middle track is a group
# element in unique amalgam normal form, padded only after its terminal.
# Deletion cannot increase the number of blocks: normalization merges
# adjacent factors or propagates a b without creating a block. Thus the
# top track always provides enough clock ticks for every middle track.
def compose(U,V,limit=80000):
    T,F,s=U; P,G,r=V
    bad,dead=deadid(U),deadid(V)
    ud=[[(h,m,int(row[8*h+m])) for h,m in product(range(8),repeat=2)
         if row[8*h+m]!=bad] for row in T]
    vd=[[[(l,int(row[8*m+l])) for l in range(8) if row[8*m+l]!=dead]
         for m in range(8)] for row in P]
    width=len(P)
    @lru_cache(None)
    def arcs(i):
        u,v=divmod(i,width)
        return tuple((8*h+l,a*width+b) for h,m,a in ud[u] for l,b in vd[v][m])
    empty=frozenset()
    first=frozenset((s*width+r,))
    states=[first,empty]; ids={first:0,empty:1}; rows=[]; out=[]
    for S in states:
        out.append(int(any(F[i//width] and G[i%width] for i in S)))
        nxt={}
        for i in S:
            for a,j in arcs(i):
                if a not in nxt: nxt[a]={j}
                else: nxt[a].add(j)
        row=[1]*64
        for a,L in nxt.items():
            K=frozenset(L)
            j=ids.get(K)
            if j is None:
                j=ids[K]=len(states); states.append(K)
            row[a]=j
        rows.append(row)
        if len(states)>limit: raise RuntimeError(("subset limit",len(rows),len(states)))
    print("raw subsets, elementary pairs",len(states),arcs.cache_info().currsize,flush=True)
    return minimize(rows,out)

def names(n):
    gs=[[] for _ in range(n+1)]
    def walk(p,u):
        for b in (0,1):
            if len(u)+b<=n: gs[len(u)+b].append((p+(E0+b,),u+'b'*b))
        for h in range(1,6):
            if (not p or typ(p[-1])!=typ(h)) and len(u)+wt[h]<=n:
                walk(p+(h,),u+text[h])
    walk((),'')
    return gs

def check_bru(D,k,gs):
    pairs=edges=0
    for n in range(k,len(gs)):
        for y,u in gs[n]:
            layer={(((),0))}
            for letter in u:
                layer |= {norm(''.join(text[h] for h in p)+'b'*b+letter)
                          for p,b in layer}
            want={p+(E0+b,) for p,b in layer if sum(wt[h] for h in p)+b==n-k}
            got={x for x,_ in gs[n-k] if read(D,y,x)}
            assert want==got,(u,k,want^got)
            pairs+=len(gs[n-k]); edges+=len(want)
    return pairs,edges
'''
Path('six_comp.py').write_text(src)
from six_comp import *
top=time.monotonic()
one=load('six_ref1')
save('six_bru1',one)
D=one
gs=names(8)
for k in range(2,6):
    start=time.monotonic()
    D=compose(D,one)
    save('six_bru'+str(k),D)
    print("corank, minimized, oracle (pairs,comparabilities), seconds:",
          k,len(D[0]),check_bru(D,k,gs),round(time.monotonic()-start,2),flush=True)
    if time.monotonic()-top>120 or len(D[0])>4000:
        break
```
