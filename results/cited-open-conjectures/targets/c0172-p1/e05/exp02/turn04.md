```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Minisat22, Glucose4

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

F=[tuple(sorted(t)) for t in [
 (0,1,2),(0,1,7),(0,6,7),(0,5,6),(0,4,5),(0,3,4),(0,2,3),
 (2,3,11),(3,4,11),(4,5,12),(5,6,12),(1,7,9),(7,9,13),(8,9,13),
 (1,8,9),(1,2,8),(2,8,10),(2,10,11),(4,11,12),(10,11,12),
 (6,10,12),(6,10,13),(6,7,13),(8,10,13)]]
P=[list(range(14)),[1,0,2]+list(range(14,25)),[0,18,1]+list(range(25,36))]
K={p[v] for p in P for v in (3,5,9)}
BF=[]; label=[]; loc=[]
for i,p in enumerate(P):
    for j,f in enumerate(F):
        if j==0 or (i==1 and j==1):
            continue
        if (i==0 and j==1) or (i==2 and j==6):
            pass  # The two exterior ab faces restored by the final gluing.
        BF.append(tuple(sorted(p[v] for v in f)))
        label.append(i)
        loc.append(j)
# Copy 3 loses 012,023 but recovers 023; copy 1 similarly recovers 017.
assert len(BF)==68 and len(set(BF))==68
E=sorted({e for f in BF for e in combinations(f,2)})
LE=sorted({e for f in F for e in combinations(f,2)})
eidx={e:j for j,e in enumerate(E)}
Lidx={e:j for j,e in enumerate(LE)}
A=sum(1<<j for j,f in enumerate(BF) if K.isdisjoint(f))
Larea=[sum(1<<l for j,l in enumerate(loc) if label[j]==i and A>>j&1) for i in range(3)]
def nbs(n,ee):
    return [sum(1<<(u^v^x) for u,v in ee if x in (u,v)) for x in range(n)]
N=nbs(36,E); LN=nbs(14,LE)
assert len(E)==102 and len(K)==9 and all(N[v].bit_count()==4 for v in K)
dual=[[] for _ in BF]
efaces=[]
loss=[]
for e in E:
    ff=[j for j,f in enumerate(BF) if set(e)<=set(f)]
    assert len(ff)==2
    i,j=ff
    h=len(efaces)
    dual[i].append((j,h)); dual[j].append((i,h))
    efaces.append((1<<i)|(1<<j))
    loss.append(sum(1<<v for v in e if v in K))

def tripods():
    for root,adj in enumerate(dual):
        arms=[]
        for q,j in adj:
            store=defaultdict(list)
            def grow(v,visited,cut,dm,k):
                store[k,label[v]].append((visited,cut,dm))
                if k<10:
                    for w,h in dual[v]:
                        if w==root or visited>>w&1 or dm&loss[h]:
                            continue
                        grow(w,visited|1<<w,cut|1<<h,dm|loss[h],k+1)
            grow(q,1<<q,1<<j,loss[j],1)
            arms.append(store)
        for (u,i),xs in arms[0].items():
            for (v,j),ys in arms[1].items():
                if i==j or u+v>=12: continue
                for w in range(1,13-u-v):
                    zs=arms[2].get((w,3-i-j),())
                    if not zs: continue
                    for a,ac,ad in xs:
                        for b,bc,bd in ys:
                            if a&b or ad&bd: continue
                            for z,zc,zd in zs:
                                if not ((a|b)&z or (ad|bd)&zd):
                                    yield ac|bc|zc, (1<<root)|a|b|z, ad|bd|zd, u+v+w

def onehot(s,n):
    for v in range(n):
        xx=[4*v+i+1 for i in range(4)]
        s.add_clause(xx)
        for a,b in combinations(xx,2): s.add_clause([-a,-b])
class Oracle:
    def __init__(self,n,ff):
        self.n=n; self.ff=ff; self.s=Minisat22(); self.starvar={}
        onehot(self.s,n)
        for v in range(3):
            for i in range(v+1,4): self.s.add_clause([-(4*v+i+1)])
        self.r=[4*n+1+j for j in range(len(ff))]
        for t,f in zip(self.r,ff):
            for u,v in combinations(f,2):
                for i in range(4):
                    self.s.add_clause([-t,-(4*u+i+1),-(4*v+i+1)])
    def star(self,ne,k):
        if (ne,k) not in self.starvar:
            t=4*self.n+1+len(self.ff)+len(self.starvar)
            self.starvar[ne,k]=t
            for bad in combinations(range(4),k-1):
                self.s.add_clause([-t]+[4*u+i+1 for u in bits(ne) for i in range(4) if i not in bad])
        return self.starvar[ne,k]
    def get(self,nb,need,mask,active):
        ass=[self.r[j] for j in bits(mask)]
        ass += [self.star(nb[v],need[v]) for v in bits(active) if need[v]>=2]
        if not self.s.solve(assumptions=ass): return None
        m=self.s.get_model()
        return tuple(next(i for i in range(4) if m[4*v+i]>0) for v in range(self.n))

def prof(c,nb,need,ff,allowed):
    d=sum(1<<v for v,s in enumerate(nb) if len({c[u] for u in bits(s)})<need[v])
    r=sum(1<<j for j in bits(allowed) if len({c[u] for u in ff[j]})<3)
    return d,r

gproj=[]
for p in P:
    gproj.append({eidx[tuple(sorted((p[u],p[v])))]:j for j,(u,v) in enumerate(LE)})
pieces=[sum(1<<h for h in m) for m in gproj]
LEF=[sum(1<<j for j,f in enumerate(F) if set(e)<=set(f)) for e in LE]
@lru_cache(None)
def localinfo(i,ec):
    nb=LN[:]; fs=Larea[i]
    for h in bits(ec):
        j=gproj[i][h]; u,v=LE[j]
        nb[u]^=1<<v; nb[v]^=1<<u
        fs &= ~LEF[j]
    return tuple(nb),fs

O=Oracle(14,F); OB=Oracle(36,BF)
@lru_cache(None)
def localw(i,ec,active,three):
    nb,fs=localinfo(i,ec)
    # These seam triangles are merely a sufficient condition for joining.
    fs |= (3 if i==1 else 1)
    need=[3 if three>>v&1 else min(3,s.bit_count()) for v,s in enumerate(nb)]
    c=O.get(nb,need,fs,active)
    if c is not None:
        d,r=prof(c,nb,need,F,fs)
        assert not(d&active or r)
    return c
shared=(0,1,2,18)
occ={u:[(i,p.index(u)) for i,p in enumerate(P) if u in p] for u in shared}
priv=[sum(1<<v for v,u in enumerate(p) if u not in shared) for p in P]
def joined(cut):
    ecs=[cut&m for m in pieces]
    nn=[localinfo(i,ec)[0] for i,ec in enumerate(ecs)]
    active=priv[:]; three=[0]*3
    for u in shared:
        i,v=max(occ[u],key=lambda t:(nn[t[0]][t[1]].bit_count(),t[0]!=1))
        if nn[i][v].bit_count()<3: return False
        active[i]|=1<<v; three[i]|=1<<v
    return all(localw(i,ecs[i],active[i],three[i]) is not None for i in (1,0,2))

def direct(nb,mark):
    adj=[set(bits(s)) for s in nb]
    for j in bits(mark):
        u=len(adj)
        adj.append(set(BF[j]))
        for v in BF[j]: adj[v].add(u)
    n=len(adj)
    with Glucose4() as s:
        onehot(s,n)
        for v,ne in enumerate(adj):
            y=[4*n+4*v+i+1 for i in range(4)]
            for i,t in enumerate(y):
                s.add_clause([-t]+[4*u+i+1 for u in ne])
            for q in combinations(y,5-min(3,len(ne))): s.add_clause(list(q))
        return s.solve()

V=(1<<36)-1
def residual(cut,eligible):
    nb=N[:]
    for j in bits(cut):
        u,v=E[j]; nb[u]^=1<<v; nb[v]^=1<<u
    need=[min(3,s.bit_count()) for s in nb]
    c=OB.get(nb,need,eligible,V)
    if c is not None:
        assert prof(c,nb,need,BF,eligible)==(0,0)
        return 'universal',1,None
    ff=list(bits(eligible)); h=len(ff)
    steps=[]
    with Minisat22() as sels:
        # g_j means guard present; y_v means no chosen guard touches v.
        for v in range(36):
            ys=h+v+1
            near=[i+1 for i,j in enumerate(ff) if v in BF[j]]
            sels.add_clause([ys]+near)
            for x in near: sels.add_clause([-ys,-x])
        mark=eligible
        while True:
            cov=0
            for j in bits(mark):
                for v in BF[j]: cov|=1<<v
            active=V^cov
            c=OB.get(nb,need,mark,active)
            if c is None:
                assert not direct(nb,mark)
                return 'ZERO',len(steps),([E[j] for j in bits(cut)],[BF[j] for j in bits(mark)])
            d,r=prof(c,nb,need,BF,eligible)
            assert not (d&active or r&mark)
            # Enlarge this mask certificate without ever sacrificing a constraint already met.
            for isface,t in [(False,v) for v in bits(d)]+[(True,j) for j in bits(r)]:
                if not ((r if isface else d)>>t&1): continue
                q=OB.get(nb,need,(eligible^r)|((1<<t) if isface else 0),
                         (V^d)|((1<<t) if not isface else 0))
                if q is not None:
                    c=q; d,r=prof(c,nb,need,BF,eligible)
            steps.append((d,r))
            hit=[i+1 for i,j in enumerate(ff) if r>>j&1]
            hit += [h+v+1 for v in bits(d)]
            sels.add_clause(hit)
            if not sels.solve(): return 'cover',len(steps),steps
            m=sels.get_model()
            mark=sum(1<<j for i,j in enumerate(ff) if m[i]>0)

start=monotonic()
hist=Counter(); tally=Counter(); pending=[]; hardest=None
for cut,fs,dm,k in tripods():
    assert fs.bit_count()==k+1
    allowed=A&~fs
    tally[k,dm.bit_count()]+=1
    if joined(cut):
        hist['joined',1,'cuts']+=1; hist['joined',1,'masks']+=1<<allowed.bit_count()
    else:
        pending.append((cut,allowed,dm,k))
print("B eligible original faces",A.bit_count(),"all eligible tripods by length",
      {k:sum(tally[k,d] for d in range(10)) for k in range(3,13)},
      "demotions",{d:sum(tally[k,d] for k in range(3,13)) for d in range(10)},flush=True)
print("joined, pending",hist['joined',1,'cuts'],len(pending),"elapsed",round(monotonic()-start,1),flush=True)
pending.sort(key=lambda t:(-t[2].bit_count(),t[3],t[0]))
for ix,(cut,allowed,dm,k) in enumerate(pending):
    if monotonic()-start>258:
        print("budget: residual processed",ix,"of",len(pending),flush=True)
        break
    if ix and ix%3000==0:
        OB.s.delete(); OB=Oracle(36,BF)
    mode,n,info=residual(cut,allowed)
    if mode=='ZERO':
        print("INDEPENDENT ZERO",info,flush=True)
        break
    hist[mode,n,'cuts']+=1; hist[mode,n,'masks']+=1<<allowed.bit_count()
    if mode=='cover' and (hardest is None or n>hardest[0]):
        hardest=(n,[E[j] for j in bits(cut)],tuple(bits(dm)),allowed.bit_count(),
                 [(list(bits(d)),list(bits(r))) for d,r in info])
else:
    print("B tripods COMPLETE")
print("mode, witnesses, cuts, masks",
      [(a,b,hist[a,b,'cuts'],hist[a,b,'masks']) for a,b in sorted({(x,y) for x,y,_ in hist})])
print("hardest",hardest,"elapsed",round(monotonic()-start,1))
```
