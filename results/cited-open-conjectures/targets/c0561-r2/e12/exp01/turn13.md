```python
from itertools import permutations
from collections import Counter
from functools import lru_cache
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# For the unbalanced missing pair, test all containers with one forced
# member off the dominant rank. These include BOTH residuals at N=94
# (swapping the singleton tags interchanges them). Re-optimize how
# missing-trace losses are charged; never use an unverified LP optimum.
def bits(A): return sum(1 << x for x in A)
def elems(B):
    while B:
        b=B&-B; B-=b
        yield b.bit_length()-1
def subs(s):
    t=s
    while True:
        yield t
        if not t:return
        t=(t-1)&s
V=list(range(128,512))
probes=[(k,[bits(x for x in V if x&s==t) for t in subs(s)],(1<<s)|(1<<(511^s)))
        for s in range(512) if (k:=s.bit_count()) in (3,4)]
def get_events(F,L,N):
    full=F|L; h=full.bit_count()-N
    base=756+63*35-84*N; es=Counter()
    for k,cs,am in probes:
        if not all(c&full for c in cs):continue
        groups=[(cs,48 if k==3 else 14)]
        if k==4 and full&am:groups.append((cs+[am],14))
        for g,w in groups:
            base+=w
            small=[]
            for e in sorted({c&L for c in g if not c&F and (c&L).bit_count()<=h},key=int.bit_count):
                if all(e&z!=z for z in small):
                    es[e]+=w
                    small.append(e)
    return base,es,h

def bound(es,h,opt=False):
    if not es:return 0
    d=lcm(*range(1,h+1))
    costs=Counter()
    for e,w in es.items():
        for x in elems(e):costs[x]+=w*d//e.bit_count()
    easy=sum(sorted(costs.values(),reverse=True)[:h])//d
    if not opt:return easy
    # Allocate each event's weight across its required holes. Minimize
    # the sum of the h largest total loads (linear epigraph).
    xs=list(costs); ix={x:i for i,x in enumerate(xs)}
    edges=[tuple(elems(e)) for e in es]; weights=list(es.values())
    nr=len(xs); ne=len(edges); nv=1+nr+sum(map(len,edges))
    I=[];J=[];D=[]; K=[];M=[];Q=[]; start=[]; p=1+nr
    for i in range(nr):I.extend((i,i));J.extend((0,i+1));D.extend((-1,-1))
    for j,E in enumerate(edges):
        start.append(p)
        for x in E:
            I.append(ix[x]);J.append(p);D.append(1)
            K.append(j);M.append(p);Q.append(1)
            p+=1
    A=coo_matrix((D,(I,J)),shape=(nr,nv)).tocsr()
    B=coo_matrix((Q,(K,M)),shape=(ne,nv)).tocsr()
    c=np.zeros(nv);c[0]=h;c[1:1+nr]=1
    res=linprog(c,A_ub=A,b_ub=np.zeros(nr),A_eq=B,b_eq=weights,
                bounds=(0,None),method="highs")
    if not res.success:raise RuntimeError(res.message)
    scale=100000
    exact=Counter()
    for E,p,w in zip(edges,start,weights):
        left=w*scale
        for i,x in enumerate(E[:-1]):
            u=max(0,min(left,round(scale*res.x[p+i])))
            exact[x]+=u;left-=u
        exact[E[-1]]+=left
    return min(easy,sum(sorted(exact.values(),reverse=True)[:h])//scale)

def canon(e,f):
    # Row-order-free canonical form via all bulk permutations fixing f.
    # Only needed for first-level missing trace cells, which arise from
    # a probe plus trace. Canonicalizing their labels directly is cheaper.
    return None

cases=[]
for r in (4,5):
    for tag in (1,3): # tag 2 equivalent to tag 1
        for k in range(8):
            f=(tag<<7)|((1<<k)-1)
            if (r==4 and f.bit_count()<=4) or (r==5 and f.bit_count()>=5):continue
            L=bits(x for x in V if x.bit_count()==r and x&f not in (x,f))
            if 1+L.bit_count()>=86:cases.append((r,f,L))
print("one-off nontrivial orbit representatives (rank, forced mask, capacity)",
      [(r,f,1+L.bit_count()) for r,f,L in cases],flush=True)

start=monotonic(); ct=Counter()
@lru_cache(None)
def stabilizer(f):
    A=[i for i in range(7) if f>>i&1];B=[i for i in range(7) if not f>>i&1]
    trans=[]
    for p in permutations(A):
        for q in permutations(B):
            m=dict(zip(A+B,p+q))
            trans.append([sum(1<<m[i] for i in range(7) if x>>i&1) for x in range(128)])
    return trans
def event_reps(E,f):
    todo=set(E);ans=[]
    while todo:
        e=todo.pop();ans.append(e)
        X=list(elems(e))
        for m in stabilizer(f):
            v=bits((x&384)|m[x&127] for x in X)
            todo.discard(v)
    return sorted(ans,key=int.bit_count)

def certify(f,L,N):
    F=1<<f
    base,es,h=get_events(F,L,N)
    if bound(es,h)<=base:return "equal"
    if bound(es,h,True)<=base:return "optimized"
    # If only singleton events fire, bound those alone. Otherwise force
    # the deletion of a whole multi-witness cell, modulo symmetries.
    singles={e:w for e,w in es.items() if e.bit_count()==1}
    if bound(singles,h)>base:return "unresolved-singletons"
    for e in event_reps([e for e in es if e.bit_count()>1],f):
        b,E,a=get_events(F,L^e,N);ct["forced trace orbit"]+=1
        if bound(E,a)>b and bound(E,a,True)>b:
            return "unresolved-branch"
    return "trace-branch"

for N in range(94,85,-1):
    rr=[]
    for r,f,L in cases:
        if 1+L.bit_count()>=N:
            if monotonic()-start>235:break
            rr.append((r,f,certify(f,L,N)))
    print("N",N,"completed",len(rr),"methods",dict(Counter(z for _,_,z in rr)),
          "residual orbits",[(r,f) for r,f,z in rr if z.startswith("unresolved")],
          "cumulative branches",dict(ct),"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:break
```
