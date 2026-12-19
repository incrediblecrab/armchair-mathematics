```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22, Glucose4

F=[tuple(sorted(t)) for t in [
 (0,1,2),(0,1,7),(0,6,7),(0,5,6),(0,4,5),(0,3,4),(0,2,3),
 (2,3,11),(3,4,11),(4,5,12),(5,6,12),(1,7,9),(7,9,13),(8,9,13),
 (1,8,9),(1,2,8),(2,8,10),(2,10,11),(4,11,12),(10,11,12),
 (6,10,12),(6,10,13),(6,7,13),(8,10,13)]]
P=[list(range(14)),[1,0,2]+list(range(14,25)),[0,18,1]+list(range(25,36))]
K={p[v] for p in P for v in (3,5,9)}
BF=[]; owners=[]; loc=[]
for i,p in enumerate(P):
    for j,f in enumerate(F):
        if j==0 or (i,j)==(1,1): continue
        BF.append(tuple(sorted(p[v] for v in f))); owners.append(i); loc.append(j)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def geometry(ff,n):
    ee=sorted({e for f in ff for e in combinations(f,2)})
    nn=[sum(1<<(u^v^x) for u,v in ee if x in (u,v)) for x in range(n)]
    inc=[sum(1<<j for j,f in enumerate(ff) if set(e)<=set(f)) for e in ee]
    assert all(t.bit_count()==2 for t in inc)
    return ee,nn,inc
E,N,I=geometry(BF,36); LE,LN,LI=geometry(F,14)
assert len(E)==102 and len(set(BF))==68 and len(K)==9 and all(N[v].bit_count()==4 for v in K)
A=sum(1<<j for j,f in enumerate(BF) if K.isdisjoint(f))
LA=sum(1<<j for j,f in enumerate(F) if set(f).isdisjoint((3,5,9)))
areas=[sum(1<<loc[j] for j in bits(A) if owners[j]==i) for i in range(3)]
proj=[{E.index(tuple(sorted((p[u],p[v])))):j for j,(u,v) in enumerate(LE)} for p in P]
pieces=[sum(1<<j for j in m) for m in proj]
shared=(0,1,2,18)
occ={u:[(i,p.index(u)) for i,p in enumerate(P) if u in p] for u in shared}
priv=[sum(1<<v for v,u in enumerate(p) if u not in shared) for p in P]
fan=[sum(1<<j for j,s in enumerate(I) if s>>i&1) for i in range(68)]
loss=[sum(1<<v for v in e if v in K) for e in E]
def trees(root):
    allowed=sum(1<<j for j,s in enumerate(I) if (s&-s)>=1<<root)
    out=[s&allowed for s in fan]
    def dfs(fs,cut,front,dm,k):
        if k>=2: yield cut,fs,dm,k
        if k==12: return
        while front:
            b=front&-front; front-=b
            j=b.bit_length()-1; new=I[j]&~fs
            if new and not dm&loss[j]:
                yield from dfs(fs|new,cut|b,front|out[new.bit_length()-1],dm|loss[j],k+1)
    yield from dfs(1<<root,0,out[root],0,0)

req=[set() for _ in LN]
for j in bits(LA):
    for u,v in combinations(F[j],2): req[u].add(v); req[v].add(u)
c=[0,1,2]+[-1]*11
order=[v for v in range(3,14) if v not in (3,5,9)]
def cmap(j):
    if j==len(order):
        if all(len({c[u] for u in bits(LN[v])})>=3 for v in (3,5,9)):
            for cols in product(range(4),repeat=3):
                c[3],c[5],c[9]=cols
                yield c[:]
        return
    v=order[j]; blocked={c[u] for u in req[v]}
    for x in range(4):
        if x not in blocked:
            c[v]=x
            yield from cmap(j+1)
    c[v]=-1
maps=np.array(list(cmap(0)),dtype=np.uint8)
assert len(maps)==1792 and all(len(set(row[list(F[1])]))==3 for row in maps)
cols=(np.uint8(1)<<maps.T).copy()
pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
full=(1<<len(maps))-1
@lru_cache(None)
def screen(s):
    if s.bit_count()<=1: return full
    m=np.bitwise_or.reduce(cols[list(bits(s))],axis=0)
    return int.from_bytes(np.packbits(pop[m]>=min(3,s.bit_count()),bitorder="little").tobytes(),"little")

def onehot(s,n):
    for v in range(n):
        xx=[4*v+i+1 for i in range(4)]
        s.add_clause(xx)
        for a,b in combinations(xx,2): s.add_clause([-a,-b])
class Oracle:
    def __init__(self,n,ff):
        self.n=n; self.ff=ff; self.calls=0; self.reset()
    def reset(self):
        if hasattr(self,"s"): self.s.delete()
        self.s=Minisat22(); self.starvar={}; onehot(self.s,self.n)
        for v in range(3):
            for i in range(v+1,4): self.s.add_clause([-(4*v+i+1)])
        self.base=4*self.n+1
        for j,f in enumerate(self.ff):
            for u,v in combinations(f,2):
                for i in range(4):
                    self.s.add_clause([-(self.base+j),-(4*u+i+1),-(4*v+i+1)])
    def get(self,nn,active,mark):
        self.calls+=1
        if self.calls%8000==0: self.reset()
        ass=[self.base+j for j in bits(mark)]
        for v in bits(active):
            ne=nn[v]; k=min(3,ne.bit_count())
            if k<2: continue
            if ne not in self.starvar:
                t=self.base+len(self.ff)+len(self.starvar); self.starvar[ne]=t
                for bad in combinations(range(4),k-1):
                    self.s.add_clause([-t]+[4*u+i+1 for u in bits(ne) for i in range(4) if i not in bad])
            ass.append(self.starvar[ne])
        if not self.s.solve(assumptions=ass): return None
        m=self.s.get_model()
        return tuple(next(i for i in range(4) if m[4*v+i]>0) for v in range(self.n))
O=Oracle(14,F); OB=Oracle(36,BF)
def profile(c,nn,active,ff,allowed):
    d=sum(1<<v for v in bits(active) if len({c[u] for u in bits(nn[v])})<min(3,nn[v].bit_count()))
    r=sum(1<<j for j in bits(allowed) if len({c[u] for u in ff[j]})<3)
    return d,r

@lru_cache(32768)
def data(i,ec):
    nn=LN[:]; elig=areas[i]
    for g in bits(ec):
        j=proj[i][g]; u,v=LE[j]
        nn[u]^=1<<v; nn[v]^=1<<u; elig &= ~LI[j]
    return nn,elig

@lru_cache(None)
def masktable(h):
    total=1<<h; allm=(1<<total)-1
    return allm,[allm//((1<<(2*b))-1)*(((1<<b)-1)<<b) for b in (1<<j for j in range(h))]
@lru_cache(65536)
def piece(i,ec,active):
    nn,elig=data(i,ec); seam=(3 if i==1 else 1)
    w=full
    for v in bits(active):
        w &= screen(nn[v])
        if not w: break
    if w: return 1
    c=O.get(nn,active,elig|seam)
    if c is not None:
        assert profile(c,nn,active,F,elig|seam)==(0,0)
        return 1
    ff=list(bits(elig)); left,inc=masktable(len(ff)); allm=left; hits=[0]*14
    for j,f in enumerate(ff):
        for v in F[f]: hits[v]|=inc[j]
    steps=0
    while left:
        idx=left.bit_length()-1
        mark=sum(1<<ff[t] for t in bits(idx)); cov=0
        for t in bits(mark):
            for v in F[t]: cov|=1<<v
        c=O.get(nn,active&~cov,mark|seam)
        if c is None: return 0
        d,r=profile(c,nn,active,F,elig)
        assert not profile(c,nn,0,F,seam)[1]
        ok=allm
        for j,f in enumerate(ff):
            if r>>f&1: ok &= ~inc[j]
        for v in bits(d): ok &= hits[v]
        assert ok>>idx&1
        left &= ~ok; steps+=1
    return steps
def join(cut):
    ecs=[cut&m for m in pieces]
    nn=[data(i,ec)[0] for i,ec in enumerate(ecs)]
    active=priv[:]
    for u in shared:
        i,v=max(occ[u],key=lambda t:(nn[t[0]][t[1]].bit_count(),t[0]!=1))
        if nn[i][v].bit_count()<3: return 0
        active[i]|=1<<v
    n=1
    for i in (1,0,2):
        n*=piece(i,ecs[i],active[i])
        if not n: break
    return n

def direct(nn,mark):
    adj=[set(bits(s)) for s in nn]
    for j in bits(mark):
        g=len(adj); adj.append(set(BF[j]))
        for v in BF[j]: adj[v].add(g)
    n=len(adj)
    with Glucose4() as s:
        onehot(s,n)
        for v,ne in enumerate(adj):
            y=[4*n+4*v+i+1 for i in range(4)]
            for i,t in enumerate(y): s.add_clause([-t]+[4*u+i+1 for u in ne])
            for q in combinations(y,5-min(3,len(ne))): s.add_clause(list(q))
        return s.solve()

V=(1<<36)-1
def residual(cut,eligible):
    nn=N[:]
    for j in bits(cut):
        u,v=E[j]; nn[u]^=1<<v; nn[v]^=1<<u
    c=OB.get(nn,V,eligible)
    if c is not None:
        assert profile(c,nn,V,BF,eligible)==(0,0)
        return 1,None
    ff=list(bits(eligible)); h=len(ff); steps=[]
    with Minisat22() as sels:
        for v in range(36):
            y=h+v+1; near=[i+1 for i,j in enumerate(ff) if v in BF[j]]
            sels.add_clause([y]+near)
            for x in near: sels.add_clause([-y,-x])
        mark=eligible
        while True:
            cov=0
            for j in bits(mark):
                for v in BF[j]: cov|=1<<v
            c=OB.get(nn,V&~cov,mark)
            if c is None:
                assert not direct(nn,mark)
                return 0,([E[j] for j in bits(cut)],[BF[j] for j in bits(mark)])
            d,r=profile(c,nn,V,BF,eligible)
            assert not (d&~cov or r&mark)
            for isface,t in [(False,v) for v in bits(d)]+[(True,j) for j in bits(r)]:
                if not ((r if isface else d)>>t&1): continue
                q=OB.get(nn,(V^d)|((1<<t) if not isface else 0),
                         (eligible^r)|((1<<t) if isface else 0))
                if q is not None:
                    c=q; d,r=profile(c,nn,V,BF,eligible)
            steps.append((''.join(map(str,c)),tuple(bits(d)),tuple(bits(r))))
            sels.add_clause([i+1 for i,j in enumerate(ff) if r>>j&1]+[h+v+1 for v in bits(d)])
            if not sels.solve(): return len(steps),steps
            m=sels.get_model()
            mark=sum(1<<j for i,j in enumerate(ff) if m[i]>0)

start=monotonic(); hist=Counter(); lens=Counter(); ds=Counter(); hardest=None
nr=0; last=-1; zero=False
for root in range(68):
    for cut,fs,dm,k in trees(root):
        elig=A&~fs; n=join(cut); mode="joined"
        if not n:
            mode="global"; n,detail=residual(cut,elig)
            if not n:
                print("INDEPENDENT ZERO",detail,flush=True); zero=True; break
            if n>1 and (hardest is None or n>hardest[0]):
                hardest=(n,[E[j] for j in bits(cut)],tuple(bits(dm)),elig.bit_count(),detail)
        hist[mode,n,"cuts"]+=1; hist[mode,n,"masks"]+=1<<elig.bit_count()
        lens[k]+=1; ds[dm.bit_count()]+=1; nr+=1
        if nr%1000==0 and monotonic()-start>258: break
    else:
        last=root
        if root in (11,23,35,47,59): print("through root",root,"cuts",nr,"seconds",round(monotonic()-start,1),flush=True)
        continue
    break
print("complete",last==67,"last complete root",last,"cuts",nr,"masks",sum(v for (a,b,t),v in hist.items() if t=="masks"))
print("lengths",sorted(lens.items()),"demotions",sorted(ds.items()))
print("mode, map count or product bound, cuts, masks",
      [(a,b,hist[a,b,'cuts'],hist[a,b,'masks']) for a,b in sorted({(x,y) for x,y,_ in hist})])
print("hardest directly covered B cut",hardest,"seconds",round(monotonic()-start,1))
```
