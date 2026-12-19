```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Exact joint search on the surviving opened C6 + P5 + P5 template.
start = monotonic()
ALL = 32767
E = ((0,4),(1,5),(2,2),(2,3),(3,3),(3,7),(4,4),
     (4,5),(5,0),(5,6),(6,1),(6,6),(7,2))
col = lambda j: 7 if j == 7 else 8+j
H = tuple((i,col(j)) for i,j in E)
pairs = list(combinations(range(7),2))
pc = np.array([i.bit_count() for i in range(32768)], dtype=np.int16)
a = np.arange(256)
sub = (a[:,None] >> np.arange(8)) & 1
states = [(u,b) for u in range(256) for b in range(128)
          if not u&b and (127&~(u|b)).bit_count()<=2]
sid = np.full((256,128),-1,dtype=np.int16)
for s,(u,b) in enumerate(states):
    sid[u,b]=s

def side(t):
    ans = np.zeros((len(states),21),dtype=bool)
    demand = sub @ np.array(t)
    for s,(u,b) in enumerate(states):
        # Hall/flow inequalities for unit cells and prescribed column sums.
        cnt = np.where((b>>np.arange(7))&1,pc[a&~u,None],pc[a,None])-sub[:,:7]
        slack = np.minimum(cnt,3).sum(1)-demand
        if slack.min()<0:
            continue
        hi = (cnt>=3).astype(np.int16)
        ans[s] = [np.all(hi[:,j]+hi[:,k]<=slack) for j,k in pairs]
    return ans

tq,tp = [tuple(4-sum(x[k]==v for x in E) for v in range(8)) for k in (0,1)]
qo,po = side(tq),side(tp)
occ=np.zeros((256,256),dtype=np.int8)
who=np.zeros_like(occ)
for e,(i,j) in enumerate(E):
    ij=np.ix_(np.where(sub[:,i])[0],np.where(sub[:,j])[0])
    occ[ij]+=1
    who[ij]=e
raw=[[] for _ in E]
v=np.arange(32768,dtype=np.int32)
for i,j in combinations(range(15),2):
    S=(1<<i)|(1<<j)
    x=v[((v&S)==0)&(pc[v]>=2)&(pc[v]<=11)]
    y=ALL^(x|S)
    u,c=x&255,(y>>8)|(y&128)
    keep=occ[u,c]==1
    x,y,u,c=x[keep],y[keep],u[keep],c[keep]
    e=who[u,c]
    q,p=sid[u,y&127],sid[c,x>>8]
    keep=qo[q].any(1)&po[p].any(1)
    for k in range(len(E)):
        ix=(e==k)&keep
        if ix.any():
            raw[k].append(np.stack([x[ix],y[ix],q[ix],p[ix]]))
raw=[np.concatenate(g,axis=1) for g in raw]

# Exact color-preserving light-placement orbits under the two path flips.
def orbit(L):
    ans=set()
    for f in (0,1):
        for g in (0,1):
            q=list(range(7)); p=q[:]
            if f:
                q[0],q[1]=1,0
                p[4],p[5]=5,4
            if g:
                q[5],q[6]=6,5
                p[0],p[1]=1,0
            assert {(q[i] if i<7 else 7,p[j] if j<7 else 7) for i,j in E}==set(E)
            ans.add(tuple(sorted((p[i],q[j]) for i,j in L)))
    return ans

placements=set(tuple(zip(p,q)) for p in pairs for qq in pairs for q in permutations(qq))
reps=[]
while placements:
    L=min(placements)
    orb=orbit(L)
    assert orb<=placements
    reps.append((L,len(orb)))
    placements-=orb
assert sum(w for _,w in reps)==882

groups=[(e,f,0 if H[e][1]==H[f][1] else 1)
        for e,f in combinations(range(len(E)),2)
        if H[e][0]==H[f][0] or H[e][1]==H[f][1]]

def local(L):
    ip=pairs.index(tuple(sorted(i for i,j in L)))
    iq=pairs.index(tuple(sorted(j for i,j in L)))
    out=[]
    for x,y,q,p in raw:
        ok=qo[q,iq]&po[p,ip]
        for i,j in L:
            ok &= (((x>>(8+i))&(y>>j)&1)==0)
        out.append(np.stack([x[ok],y[ok]]))
    return out

def prune(ds,sets):
    while all(d.shape[1] for d in ds):
        changed=False
        for e,f,ax in groups:
            m,n=ds[e][ax],ds[f][ax]
            if not len(m) or not len(n):
                return False
            if sets:
                a,ai=np.unique(m,return_inverse=True)
                b,bi=np.unique(n,return_inverse=True)
                ok=(a[:,None]&b)==0
                l,r=ok.any(1)[ai],ok.any(0)[bi]
            else:
                l,r=(pc[m]+pc[n].min()<=12),(pc[n]+pc[m].min()<=12)
            if not l.all() or not r.all():
                ds[e],ds[f]=ds[e][:,l],ds[f][:,r]
                changed=True
        if not changed:
            return True
    return False

hist=Counter()
weighted=Counter()
surv=[]
for L,w in reps:
    ds=local(L)
    if not all(d.shape[1] for d in ds):
        stage='empty'
    elif not prune(ds,False):
        stage='sizes'
    elif not prune(ds,True):
        stage='disjoint'
    else:
        stage='to-SAT'
        surv.append((sum(d.shape[1] for d in ds),L,w,ds))
    hist[stage]+=1
    weighted[stage]+=w
print("placement orbits",len(reps),"orbit outcomes",dict(hist),
      "labeled outcomes",dict(weighted),"seconds",round(monotonic()-start,1),flush=True)
if surv:
    print("surviving cut-domain totals min,max",min(z[0] for z in surv),
          max(z[0] for z in surv),flush=True)

def bits(m):
    m=int(m)
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

deletions=[sum(1<<s for s in S) for d in range(3) for S in combinations(range(15),d)]
def reach(D,i,live):
    seen=fr=1<<i
    while fr:
        z=0
        for u in bits(fr):
            z|=D[u]
        fr=z&live&~seen
        seen|=fr
    return seen

def solve(L,ds):
    pool=IDPool()
    clause=[]
    A={(i,j):pool.id(('a',i,j)) for i in range(15) for j in range(15)
       if i!=j and ((i<=7 and j<7) or (i>=8 and j>=7))}
    F=set(H)|{(8+i,j) for i,j in L}
    for k in range(2):
        for u in range(15):
            deg=(4 if (u<=7 if k==0 else u>=7) else 3)-sum(e[k]==u for e in F)
            lits=[z for e,z in A.items() if e[k]==u]
            clause+=CardEnc.equals(lits,deg,vpool=pool,encoding=EncType.seqcounter).clauses
    X=[[pool.id(('x',e,i)) for i in range(15)] for e in range(len(E))]
    Y=[[pool.id(('y',e,i)) for i in range(15)] for e in range(len(E))]
    for e,f,ax in groups:
        V=(X,Y)[ax]
        for i in range(15):
            clause.append([-V[e][i],-V[f][i]])
    for e,(xs,ys) in enumerate(ds):
        sels=[]
        for x,y in zip(xs,ys):
            s=pool.id()
            sels.append(s)
            for i in bits(x): clause.append([-s,X[e][i]])
            for j in bits(y): clause.append([-s,Y[e][j]])
        clause.append(sels)
        for (i,j),z in A.items():
            clause.append([-X[e][i],-Y[e][j],-z])
    with Solver(name='g4',bootstrap_with=clause) as solver:
        while True:
            solver.conf_budget(20000)
            res=solver.solve_limited()
            if res is None: return 'budget'
            if not res: return 'UNSAT'
            model=set(solver.get_model())
            arcs=F|{ij for ij,z in A.items() if z in model}
            D=[sum(1<<j for i,j in arcs if i==u) for u in range(15)]
            added=0
            for S in deletions:
                live=ALL^S
                for i in bits(live):
                    x=reach(D,i,live)
                    if x!=live:
                        y=live^x
                        assert not any((x>>u)&(y>>v)&1 for u,v in F)
                        solver.add_clause([z for (u,v),z in A.items() if (x>>u)&(y>>v)&1])
                        added+=1
                        break
            if added: continue
            assert len(deletions)==121 and len(arcs)==53
            assert all(not (D[i].bit_count()==sum(v==i for u,v in arcs)==3) for i in range(15))
            cert=[]
            for i,j in sorted(arcs):
                T=D[:]; T[i]^=1<<j
                for S in deletions[16:]:
                    if S&((1<<i)|(1<<j)): continue
                    x=reach(T,i,ALL^S)
                    if x>>j&1: continue
                    y=ALL^(x|S)
                    assert sum((D[u]&y).bit_count() for u in bits(x))==1
                    cert.append((i,j,S,x,y))
                    break
                else: raise AssertionError((i,j))
            print("COUNTEREXAMPLE row masks",D,"certificates (i,j,S,X,Y)",cert,flush=True)
            return 'certified'

out=Counter(); labeled=Counter()
for total,L,w,ds in sorted(surv,key=lambda z:z[:2]):
    if monotonic()-start>240: break
    r=solve(L,ds)
    out[r]+=1; labeled[r]+=w
    if sum(out.values())<=3 or sum(out.values())%25==0 or r=='certified':
        print("SAT placement",L,"cuts",total,"result",r,"progress",dict(out),flush=True)
    if r=='certified': break
print("joint results orbit/labeled",dict(out),dict(labeled),
      "not started",len(surv)-sum(out.values()),"seconds",round(monotonic()-start,1))
```
