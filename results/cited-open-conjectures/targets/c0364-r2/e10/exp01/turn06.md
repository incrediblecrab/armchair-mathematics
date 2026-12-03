```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from math import gcd
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Check a dimension-four stratum without bounding any partition part.
# The SAT variables describe necessary threshold conditions, not actual hives.
P=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(P)}
inside=[k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges,R=[],[]
for k,(i,j) in enumerate(P):
    star=[ix.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v=star[a],star[a-1],star[a+1]
        if None not in (q,u,v):
            row=np.zeros(45,dtype=np.int64)
            row[[k,q]],row[[u,v]]=1,-1
            R.append(row)
            edges.append((k,q))
R=np.array(R)
D=R[:,inside]
ALL=(1<<84)-1
ei={frozenset(e):k for k,e in enumerate(edges)}
def rot(p,s):
    i,j=p
    for _ in range(s): i,j=8-i-j,i
    return i,j
stars=[]
eq=[]
for k in inside:
    i,j=P[k]
    sp=[ei[frozenset((k,ix[i+x,j+y]))] for x,y in dirs]
    assert not np.any(np.array(dirs).T@R[sp])
    stars.append((sum(1<<l for l in sp),[sum(1<<sp[i] for i in c) for c in
                  ((0,3),(1,4),(2,5),(0,2,4),(1,3,5))]))
    for a,b,c,d in ((0,5,2,3),(2,1,4,5),(4,3,0,1)):
        z=tuple(sp[x] for x in (a,b,c,d))
        assert np.array_equal(R[z[0]]+R[z[1]],R[z[2]]+R[z[3]])
        eq.append(z)
walls=[[tuple(l for l,e in enumerate(edges) if ix[rot((j,0),s)] in e)
        for j in range(1,8)] for s in range(3)]
absent=[[sum(1<<l for j,e in enumerate(w) if not m>>j&1 for l in e)
         for m in range(128)] for w in walls]
def bits(x):
    while x:
        t=x&-x
        yield t.bit_length()-1
        x-=t
def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def close(q):
    u=ALL&~(absent[0][q[0]]|absent[1][q[1]]|absent[2][q[2]])
    while True:
        old=u
        for st,cs in stars:
            v=u&st
            if v and v!=st:
                t=0
                for c in cs:
                    if c&v==c: t|=c
                u&=~(v^t)
        if u==old: return u
def egcd(a,b):
    if not b: return abs(a),1 if a>0 else -1,0
    g,x,y=egcd(b,a%b)
    return g,y,x-(a//b)*y
r2=[sum(1<<int(i) for i in np.flatnonzero(r)) for r in R]
@lru_cache(maxsize=4096)
def geom(u):
    rows=list(bits(ALL^u))
    E=D[rows].copy()
    B=np.eye(21,dtype=np.int64)
    while E.size and np.any(E):
        rr,cc=np.where(abs(E)==1)
        if len(rr):
            i,j=int(rr[0]),int(cc[0])
            r=E[i]*E[i,j]
            keep=np.arange(E.shape[1])!=j
            B=B[:,keep]-B[:,j,None]*r[None,keep]
            E=E[:,keep]-E[:,j,None]*r[None,keep]
        else:
            i=int(np.where(np.any(E!=0,axis=1))[0][0])
            nz=np.flatnonzero(E[i])
            j=int(nz[0])
            for t in nz[1:]:
                a,b=int(E[i,j]),int(E[i,t])
                g,x,y=egcd(a,b)
                U=np.array([[x,-b//g],[y,a//g]],dtype=np.int64)
                assert x*(a//g)+y*(b//g)==1
                for M in (E,B): M[:,[j,t]]=M[:,[j,t]]@U
            assert np.count_nonzero(E[i])==1
            E=np.delete(E,j,axis=1)
            B=np.delete(B,j,axis=1)
        assert max(abs(E).max(initial=0),abs(B).max(initial=0))<10000
    A=D@B
    assert not np.any(A[rows])
    piv={}
    for i in rows:
        v=r2[i]
        while v:
            k=v.bit_length()
            if k not in piv:
                piv[k]=v
                break
            v^=piv[k]
    return A,B,42-len(piv)-B.shape[1]

def primitive(v):
    g=gcd(*v)
    return tuple(x//g for x in v) if g>1 else tuple(v)

# Exact Gordan certificate by Fourier-Motzkin. Every derived row is a
# positive combination of the originals indicated by its support mask.
def dependence(N,zero):
    F={N[i]:1<<i for i in zero}
    for v,m in F.items():
        w=tuple(-x for x in v)
        if w in F: return m|F[w]
    while F:
        d=len(next(iter(F)))
        j=min(range(d),key=lambda j:sum(v[j]>0 for v in F)*sum(v[j]<0 for v in F))
        pos=[(v,m) for v,m in F.items() if v[j]>0]
        neg=[(v,m) for v,m in F.items() if v[j]<0]
        rest={v[:j]+v[j+1:]:m for v,m in F.items() if not v[j]}
        for v,m in pos:
            for w,n in neg:
                t=primitive([-w[j]*v[i]+v[j]*w[i] for i in range(d) if i!=j])
                h=m|n
                if not any(t): return h
                opposite=tuple(-x for x in t)
                if opposite in rest: return h|rest[opposite]
                old=rest.get(t)
                if old is None or h.bit_count()<old.bit_count(): rest[t]=h
        F=rest
    return 0

@lru_cache(None)
def grid(r):
    V=np.array(list(product(range(-r,r+1),repeat=4)),dtype=np.int64)
    return V[np.any(V,axis=1)]

# Cache globally applicable four-hive cuts. Only thresholds that are met
# can refute a model; no maximum slack is imposed. Index by a required edge.
cuts_by_edge=[[] for _ in range(84)]
seen_cuts=set()
def learn(reqs):
    t={}
    for req in reqs:
        for i,k in req: t[i]=max(t.get(i,0),k)
    key=tuple(sorted(t.items()))
    if key in seen_cuts: return
    seen_cuts.add(key)
    i=min(t,key=lambda i:len(cuts_by_edge[i]))
    cuts_by_edge[i].append(key)

def check(q,u,A,B,K,r):
    # Local state and move flags keep the SAT instances small. K compresses
    # only the observable thresholds: the top level means "at least K".
    nvar=84*K
    def new():
        nonlocal nvar
        nvar+=1
        return nvar
    def lit(i,h): return 1+int(i)*K+h-1
    cls=[]
    on=set(bits(u))
    for i in range(84):
        if i not in on:
            for h in range(1,K+1): cls.append([-lit(i,h)])
        else:
            for h in range(2,K+1): cls.append([-lit(i,h),lit(i,h-1)])
    for s,m in enumerate(q):
        for j in bits(m): cls.append([lit(i,1) for i in walls[s][j] if i in on])
    for a,b,c,d in eq:
        for a1,b1,c1,d1 in ((a,b,c,d),(c,d,a,b)):
            for x in range((K if a1 in on else 0)+1):
                for y in range((K if b1 in on else 0)+1):
                    t=x+y
                    lo=([-lit(a1,x)] if x else [])+([-lit(b1,y)] if y else [])
                    for k in range(max(1,t+1-K),min(K,t)+1):
                        cls.append(lo+([lit(c1,k)] if c1 in on else [])+
                                   ([lit(d1,t+1-k)] if d1 in on else []))
    sg={}
    for i in np.flatnonzero(np.any(A,axis=1)):
        v=primitive(tuple(map(int,A[i])))
        sg.setdefault(v,[]).append(lit(i,1))
    N=list(sg)
    pos=[]
    for group in sg.values():
        if len(group)==1: pos.append(group[0]); continue
        f=new()
        for l in group: cls.append([-f,l])
        cls.append([f]+[-l for l in group])
        pos.append(f)
    for i,n in enumerate(N):
        opp=tuple(-x for x in n)
        if opp in sg and N.index(opp)<i: cls.append([pos[i],pos[N.index(opp)]])

    V=grid(r)
    Y=-(V@A.T)
    ok=np.max(Y,axis=1)<=K
    Y=Y[ok]
    reqs=[]
    flags=[]
    for dem in Y:
        req=tuple((int(j),int(dem[j])) for j in np.flatnonzero(dem>0))
        assert req
        reqs.append(req)
        f=new()
        cls.append([f]+[-lit(i,k) for i,k in req])
        flags.append(f)
    enc=CardEnc.atmost(flags,bound=2,top_id=nvar,encoding=EncType.seqcounter)
    cls.extend(enc.clauses)
    # Learn a few cheap certified global cuts directly from feasible moves
    # at a minimal common threshold, independently of any candidate anchor.
    if len(reqs)>=3:
        order=sorted(range(len(reqs)),key=lambda i:(len(reqs[i]),reqs[i]))
        for i in range(min(3,len(order)-2)):
            learn([reqs[x] for x in order[i:i+3]])
    added=0
    for i in sorted(on):
        for req in cuts_by_edge[i]:
            if all(j in on and k<=K for j,k in req):
                cls.append([-lit(j,k) for j,k in req])
                added+=1
                if added>=96: break
        if added>=96: break
    with Solver(name='g4',bootstrap_with=cls) as sol:
        for it in range(80):
            sol.conf_budget(12000)
            res=sol.solve_limited()
            if res is False: return "excluded",it
            if res is None: return "budget",it
            model={l for l in sol.get_model() if l>0}
            zero=[i for i,f in enumerate(pos) if f not in model]
            m=dependence(N,zero)
            if not m: return "survives",it
            sol.add_clause([pos[i] for i in bits(m)])
        return "budget",80

start=monotonic()
stats=Counter()
phases=Counter()
rem=[]
last=None
pats=[p for p in combinations_with_replacement(range(128),3) if
      sum(C[i] for i in p)==17 and p<=tuple(sorted(rev[i] for i in p))]
for no,p in enumerate(pats):
    if monotonic()-start>247: break
    last=p
    qs=[p] if len(set(p))<3 else [p,(p[0],p[2],p[1])]
    gs=[(q,close(q)) for q in qs]
    gs=[(q,u,*geom(u)) for q,u in gs]
    gaps=sum(m.bit_count() for m in p)
    if any(proj<gaps for q,u,A,B,proj in gs):
        stats["deficient projection"]+=1
    else:
        choices=[(q,u,A,B) for q,u,A,B,proj in gs if A.shape[1]==4]
        success=False
        for K,r in ((1,2),(2,2),(3,3)):
            for q,u,A,B in choices:
                status,it=check(q,u,A,B,K,r)
                phases[K,status]+=1
                phases[K,"dependence cuts"]+=it
                if status=="excluded":
                    stats[f"fourth forced by level {K}"]+=1
                    success=True
                    break
            if success: break
        if not success:
            stats["unresolved"]+=1
            rem.append(p)
    if (no+1)%1000==0:
        print("prefix",no+1,dict(stats),"seconds",round(monotonic()-start,1),flush=True)
print("Dimension-four cost stratum:",len(pats),"processed lexicographic prefix:",sum(stats.values()),
      "last:",last,"counts:",dict(stats),"SAT phases:",dict(phases),
      "distinct global cuts:",len(seen_cuts),"residual examples:",rem[:20],flush=True)
```
