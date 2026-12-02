```python
from itertools import combinations, product, permutations
from collections import defaultdict, Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

start=time.monotonic()
V=[(i,j) for i in range(8) for j in range(8-i)]
ix={z:k for k,z in enumerate(V)}
inn=[k for k,(i,j) in enumerate(V) if i*j and i+j<7]
adj=[{ix[i+a,j+b] for a,b in ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
      if (i+a,j+b) in ix} for i,j in V]
rows=[]
for i in range(36):
    for j in sorted(adj[i]):
        p=adj[i]&adj[j]
        if i<j and len(p)==2:
            r=np.zeros(36,dtype=np.int32); r[[i,j]]=1; r[list(p)]=-1
            rows.append(r)
R=np.array(rows); N=R[:,inn]
assert N.shape==(63,15)
idx={tuple(r):i for i,r in enumerate(R)}
sym=[]
for perm in permutations(range(3)):
    vperm=[ix[tuple((i,j,7-i-j)[a] for a in perm[:2])] for i,j in V]
    sym.append(np.array([idx[tuple(r[vperm])] for r in R]))

# Generate the Horn functionals directly in the 36 hive heights, then
# write each as an exactly verified nonnegative combination of rhombi.
# Horn-strictness becomes a single short SAT clause per certificate.
def lr(a,b,v):
    if any(x>y for x,y in zip(a,v)) or sum(a)+sum(b)!=sum(v): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={c:k for k,c in enumerate(cells)}
    nb=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1),i) for i,j in cells]
    u,w=[0]*len(b),[0]*len(cells)
    def visit(k):
        if k==len(w): return 1
        t,r,i=nb[k]; out=0
        for x in range(w[t]+1 if t>=0 else 0,
                       1+min(i,len(b)-1,w[r] if r>=0 else len(b)-1)):
            if u[x]==b[x] or (x and u[x]==u[x-1]): continue
            u[x]+=1; w[k]=x; out+=visit(k+1); u[x]-=1
            if out>=2: return 2
        return out
    return visit(0)

I36=np.eye(36,dtype=np.int32)
E=[np.diff(I36[[ix[z] for z in path]],axis=0) for path in
   [[(i,0) for i in range(8)],[(7-i,i) for i in range(8)],[(0,i) for i in range(8)]]]
horn=[]
for r in range(1,7):
    ss=list(combinations(range(7),r))
    sh={I:tuple(x-j for j,x in reversed(list(enumerate(I)))) for I in ss}
    by=defaultdict(list)
    for K in ss: by[sum(sh[K])].append(K)
    for I,J in product(ss,repeat=2):
        for K in by[sum(sh[I])+sum(sh[J])]:
            if lr(sh[I],sh[J],sh[K])==1:
                horn.append(E[0][list(I)].sum(axis=0)+E[1][list(J)].sum(axis=0)
                            -E[2][list(K)].sum(axis=0))
assert len(horn)==2042
def ints(q):
    f=[Fraction(float(x)).limit_denominator(10000) for x in q]
    d=lcm(*(x.denominator for x in f))
    return np.array([x.numerator*(d//x.denominator) for x in f],dtype=object),d

S=Solver(name="g4")
def add(c): S.add_clause(list(map(int,c)))
def g(j,t): return 3*int(j)+int(t)
top=189
def new():
    global top
    top+=1
    return top
for j in range(63):
    for k in (1,2): add([-g(j,k+1),g(j,k)])
horncuts=set()
for v in horn:
    res=linprog(np.ones(63),A_eq=R.T,b_eq=v,bounds=(0,None),method="highs")
    assert res.success
    ids=np.flatnonzero(res.x>1e-8)
    a,d=ints(res.x[ids])
    assert min(a)>0 and np.all(a@R[ids]==d*v)
    horncuts.add(tuple(ids))
for ids in sorted(horncuts): add([g(j,1) for j in ids])
print("exact Horn positivity clauses",len(horncuts),"length histogram",
      dict(sorted(Counter(map(len,horncuts)).items())),flush=True)

# For each partition gap G, its two rhombi have sum exactly G.
# z_i <=> G_i=0. Up through cost five, runs have length <=2, and
# the codimension cost is #zeros + #adjacent zero pairs.
pairs=defaultdict(list)
for i,j in combinations(range(63),2): pairs[tuple(R[i]+R[j])].append((i,j))
zs=[]; penalty=[]
for e in E:
    arm=[]
    for gap in e[:-1]-e[1:]:
        p=pairs[tuple(gap)]
        assert len(p)==1
        i,j=p[0]; z=new(); zs.append(z); arm.append(z); penalty.append(z)
        add([-z,-g(i,1)]); add([-z,-g(j,1)]); add([z,g(i,1),g(j,1)])
    for i,j in zip(arm,arm[1:]):
        z=new(); add([-i,-j,z]); add([-z,i]); add([-z,j]); penalty.append(z)
    for i,j,k in zip(arm,arm[1:],arm[2:]): add([-i,-j,-k])
tc=ITotalizer(lits=penalty,ubound=5,top_id=top)
S.append_formula(tc.cnf.clauses); top=tc.top_id
for group in pairs.values():
    for A,Bb in permutations(group,2):
        for t,u in product(range(4),repeat=2):
            ant=([-g(A[0],t)] if t else [])+([-g(A[1],u)] if u else [])
            for k in range(1,4):
                l=t+u-k+1
                if 1<=l<=3: add(ant+[g(Bb[0],k),g(Bb[1],l)])

# Work at a lexicographic maximizer of (sum of heights, internal heights).
# After adding any three permitted descending moves there are four hives.
B=((np.arange(1,1<<15)[:,None]>>np.arange(15))&1).astype(np.int16)
more=[]
for t in (2,3):
    for js in combinations(range(15),t):
        for signs in product((-1,1),repeat=t):
            if min(signs)==max(signs) or (sum(signs),signs[0])<=(0,0): continue
            u=np.zeros(15,dtype=np.int16); u[list(js)]=signs; more.append(u)
for j in range(15):
    for m in (2,3):
        u=np.zeros(15,dtype=np.int16); u[j]=m; more.append(u)
B=np.vstack([B,more])
assert len(set(map(tuple,B)))==len(B)
T=B@N.astype(np.int16).T
assert np.max(np.abs(T))<=3
def prune(A,k):
    A=A[np.argsort(A.sum(axis=1),kind="stable")]
    m=len(A); allbits=(1<<m)-1; tabs=[]; pack=[]
    for t in range(1,int(A.max())+1):
        p=np.packbits(A>=t,axis=1,bitorder="little"); pack.append(p)
        for col in p.T:
            blocked=[int.from_bytes(np.packbits((col&(1<<i))!=0,bitorder="little").tobytes(),"little")
                     for i in range(8)]
            tab=[allbits]*256
            for v in range(254,-1,-1):
                bit=(255-v)&-(255-v)
                tab[v]=tab[v|bit]&~blocked[bit.bit_length()-1]
            tabs.append(tab)
    out=[]
    for i,row in enumerate(np.hstack(pack)):
        e=(1<<i)-1
        for tab,x in zip(tabs,row):
            e &= tab[x]
            if not e: break
        if e.bit_count()<k: out.append(i)
    return A[out]
def req(r): return [g(j,r[j]) for j in np.flatnonzero(r)]
up=prune(np.maximum(-T,0),1); down=prune(np.maximum(T,0),3)
for u in up: add([-v for v in req(u)])
neg=[]
for v in down:
    x=new(); neg.append(x); add([x]+[-w for w in req(v)])
enc=CardEnc.atmost(neg,2,top_id=top,encoding=EncType.seqcounter)
S.append_formula(enc.clauses); top=enc.nv
print("signed moves per direction",len(B),"retained requirements",len(up),len(down),
      "setup seconds",round(time.monotonic()-start,1),flush=True)

# A surviving abstract slack pattern may contradict additional identities
# or require a Horn equality not exposed by the chosen decomposition.
# Every resulting cutting clause is verified by an integer Farkas identity.
H=np.array(horn)
stats=Counter()
def certificate(A,b):
    res=linprog(np.ones(len(A)),A_eq=np.vstack([A.T,b]),
                b_eq=np.r_[np.zeros(A.shape[1]),1],bounds=(0,None),method="highs")
    if not res.success: return None
    ids=np.flatnonzero(res.x>1e-8)
    a,d=ints(res.x[ids])
    assert min(a)>0 and np.all(a@A[ids]==0) and a@b[ids]>0
    return ids
def test(ass,budget,limit):
    while time.monotonic()<limit:
        S.conf_budget(budget)
        ok=S.solve_limited(assumptions=ass)
        if ok is False: return "UNSAT"
        if ok is None: return "conflict budget"
        model=S.get_model()
        L=np.array([sum(model[g(j,k)-1]>0 for k in (1,2,3)) for j in range(63)])
        ub=np.flatnonzero(L<3)
        A=np.vstack([R,-R[ub]]); b=np.r_[L,-L[ub]]
        ids=certificate(A,b)
        if ids is None:
            ids=certificate(np.vstack([A,H]),np.r_[b,np.ones(len(H),dtype=int)])
            if ids is None:
                if not stats["unresolved real patterns"]: print("unresolved bins",L.tolist(),flush=True)
                stats["unresolved real patterns"]+=1
                return "real pattern"
            stats["Horn Farkas"]+=1
        else: stats["rhombus Farkas"]+=1
        for o in sym:
            c=[]
            for i in ids:
                if i<63:
                    if L[i]: c.append(-g(o[i],L[i]))
                elif i<len(A):
                    j=ub[i-63]; c.append(g(o[j],L[j]+1))
            add(c)
    return "wall budget"

last=0
for k in (3,4,5):
    out=test([-tc.rhs[k]],80000,time.monotonic()+min(55,240-(time.monotonic()-start)))
    print("all Horn-strict boundaries of support cost <=",k,out,dict(stats),
          "wall",round(time.monotonic()-start,1),flush=True)
    if out!="UNSAT": break
    last=k
if last<5 and time.monotonic()-start<225:
    # Split by actual boundary supports. Use the genuine triangle symmetries
    # of the three marked boundary paths for orbit reduction.
    gv=[tuple(z) for e in E for z in e[:-1]-e[1:]]
    gp={z:i for i,z in enumerate(gv)}
    os=[]
    for perm in permutations(range(3)):
        vp=[ix[tuple((i,j,7-i-j)[a] for a in perm[:2])] for i,j in V]
        # An affine rotation can reverse a path; reversing an edge and its
        # slope sign leaves the second difference unchanged.
        os.append([gp[tuple(np.array(z)[vp])] for z in gv])
    counts=Counter()
    for k in range(max(3,last+1),6):
        for r in range(1,k+1):
            for J in combinations(range(18),r):
                jset=set(J)
                if any(i%6<=3 and i+1 in jset and i+2 in jset for i in J): continue
                if r+sum(i%6!=5 and i+1 in jset for i in J)!=k: continue
                if J!=min(tuple(sorted(o[i] for i in J)) for o in os): continue
                ass=[z if i in jset else -z for i,z in enumerate(zs)]
                out=test(ass,30000,min(start+250,time.monotonic()+6))
                counts[k,out]+=1
                if sum(counts.values())%50==0:
                    print("split progress",dict(counts),"wall",round(time.monotonic()-start,1),flush=True)
                if time.monotonic()-start>=250: break
            if time.monotonic()-start>=250: break
        if time.monotonic()-start>=250: break
    print("split results, indexed by exact support cost and solver result:",dict(counts))
print("all unbounded costs certified in the global run <=",last,"refinements",dict(stats),
      "seconds",round(time.monotonic()-start,1))
```
