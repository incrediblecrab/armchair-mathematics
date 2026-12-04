```python
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction
from collections import Counter
import numpy as np

# Perimeter indices run from (0,0) clockwise, with y increasing downward.
rim = ([(x,0) for x in range(4)] + [(4,y) for y in range(4)] +
       [(x,4) for x in range(4,0,-1)] + [(0,y) for y in range(4,0,-1)])
bases = [(0,5,10,12,14), (0,5,7,12,14)]
M = [frozenset((t+s)%16 for t in b) for b in bases for s in range(16)]
eligible = {frozenset(a) for a in combinations(range(16),5)
            if len({t%2 for t in a})==2
            and not any((t+d)%16 in a for t in a for d in (1,3))}
assert len(M)==32 and set(M)==eligible
def shift(i,s): return (i//16)*16+(i+s)%16
rx = [M.index(frozenset((4-t)%16 for t in a)) for a in M]
ry = [M.index(frozenset((12-t)%16 for t in a)) for a in M]
def canon(a):
    choices = []
    for z in (a, tuple((rx[u],rx[v]) for u,v in reversed(a))):
        for q in (z, tuple((ry[v],ry[u]) for u,v in z)):
            choices.extend(q[j:]+q[:j] for j in range(len(q)))
    return min(choices)
@lru_cache(None)
def terms(col):
    return tuple(tuple((rim[t][0],rim[t][1]+4*r) for t in M[i])
                 for r,i in enumerate(col))

def oddgirth(a,reps):
    C=len(a)*reps; g={}
    def edge(u,v):
        assert u!=v
        g.setdefault(u,set()).add(v); g.setdefault(v,set()).add(u)
    for c in range(C):
        for y in range(8): edge((4*c,y),(4*c,y+1))
        for y in (0,4,8):
            for x in range(4*c,4*c+4):
                edge((x,y),((x+1)%(4*C),y))
        for r,T in enumerate(terms(a[c%len(a)])):
            for x,y in T: edge((4*c+2,4*r+2),((4*c+x)%(4*C),y))
    # Every odd cycle hits a hub; period translations cover all hub starts.
    best=9
    for c,r in product(range(len(a)),range(2)):
        root=(4*c+2,4*r+2); layer={root}
        for d in range(1,min(8,best)):
            layer={v for u in layer for v in g[u]}
            if d%2 and root in layer:
                best=d; break
    assert best in (3,5,7)
    return best

S=np.array([i for i in range(512) if not i&(i<<1)],dtype=np.int16)
SB=((S[:,None]>>np.arange(9))&1).astype(np.int16)
endidx=[(2*SB[:,y,None]+SB[None,:,y]) for y in (0,4,8)]
inner=[i for i in range(8) if not i&(i<<1)]
recipes=[(1,1,1,1,0),(2,1,1,3,0),(1,1,1,2,1)]
# Recipe = (junction, odd-position, side midpoint, hub, terminal-incidence bonus).
@lru_cache(1024)
def transfer(prev,col,recipe):
    j,o,m,h,b=recipe
    T=terms(col)
    inc=Counter(v for group in T for v in group)
    prevR=Counter(y for group in terms(prev) for x,y in group if x==4)
    sw=np.array([(j if y%4==0 else m if y%2==0 else o)
                 +b*(inc[0,y]+prevR[y]) for y in range(9)],dtype=np.int16)
    iw=[[(m if x==2 else o)+b*inc[x,y] for x in (1,2,3)] for y in (0,4,8)]
    left=SB@sw
    out=np.full((len(S),len(S)),-10000,dtype=np.int16)
    for hm in range(4):
        ban={v for r in range(2) if hm>>r&1 for v in T[r]}
        L=sum(1<<y for x,y in ban if x==0)
        R=sum(1<<y for x,y in ban if x==4)
        V=np.broadcast_to(left[:,None]+h*hm.bit_count(),out.shape).copy()
        for lane,y in enumerate((0,4,8)):
            bad=sum(1<<(x-1) for x in (1,2,3) if (x,y) in ban)
            tab=[]
            for e in range(4):
                forbidden=bad | (1 if e&2 else 0) | (4 if e&1 else 0)
                tab.append(max(sum(w for z,w in enumerate(iw[lane]) if s>>z&1)
                               for s in inner if not s&forbidden))
            V+=np.array(tab,dtype=np.int16)[endidx[lane]]
        V[(S&L)!=0,:]=-10000
        V[:,(S&R)!=0]=-10000
        np.maximum(out,V,out=out)
    # Own the left seam, all nine horizontal path interiors and both hubs.
    return out,int(sw.sum()+sum(map(sum,iw))+2*h)

def mp(X,Y): return (X[:,:,None]+Y[None,:,:]).max(axis=1)
def diagprod(X,Y): return int((X+Y.T).max())
def scores(a,reps,rec):
    P=None; W=0
    for i,col in enumerate(a):
        Q,w=transfer(a[i-1],col,rec); W+=w
        P=Q if P is None else mp(P,Q)
    D=mp(P,P)
    vals={1:int(P.diagonal().max()),2:diagprod(P,P),
          3:diagprod(D,P),4:diagprod(D,D)}
    if 8 in reps:
        F=mp(D,D); vals[8]=diagprod(F,F)
    return [(W*r,vals[r]) for r in reps]

print("mixed masks:",len(M),"seam states:",len(S),"recipes:",recipes,flush=True)
for p,du,dv,reps in [(1,0,0,(3,4,8)),(2,8,8,(2,3,4)),(2,0,8,(2,3,4)),
                      (4,4,4,(1,2,3)),(4,4,-4,(1,2,3))]:
    motifs={canon(tuple((shift(u,z*du),shift(v,z*dv)) for z in range(p)))
            for u,v in product(range(32),repeat=2)}
    counts=Counter(); best=[None]*len(recipes); positive=0
    for a in sorted(motifs):
        gs=[oddgirth(a,r) for r in reps]
        counts.update(gs)
        if 7 not in gs: continue
        for k,rec in enumerate(recipes):
            for r,g,(W,A) in zip(reps,gs,scores(a,reps,rec)):
                if g!=7: continue
                positive+=int(2*W>5*A)
                item=(Fraction(W,A),a,r,W,A)
                if best[k] is None or item[0]>best[k][0]: best[k]=item
    print("steps",(du,dv),"motif classes",len(motifs),"girth counts",dict(counts),
          "positive",positive,flush=True)
    for rec,v in zip(recipes,best):
        if v:
            q,a,r,W,A=v
            print(" ",rec,"best",str(q),"columns",a,"repeats",r,"W,A",W,A,
                  "2W-5A",2*W-5*A,flush=True)
```
