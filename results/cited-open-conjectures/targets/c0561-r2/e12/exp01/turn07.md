```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

# Smallest missing root has size 4, so h2=36,h3=84 and the target
# reduces exactly to h4 + (h4-t4) >= 6(N-84). Branch on a densest
# fiber. Relax the other fibers to distributions over actual five-point
# antichains; keep the trace and anchor information from the *same*
# local antichain together, using Hall inequalities for the possible
# global missing-trace statuses.
core=31
def elems(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x
def subs(s):
    t=s
    while True:
        yield t
        if not t:return
        t=(t-1)&s
def bits(xs):return sum(1<<x for x in xs)
adj=[bits(y for y in range(x+1,32) if x&y!=x) for x in range(32)]
families=[]
def gen(F,P):
    families.append(F)
    while P:
        x=(P&-P).bit_length()-1
        P^=1<<x
        gen(F|(1<<x),P&adj[x])
gen(0,(1<<32)-1)
assert len(families)==7581
# Each record is averaged over the actual core subsets S of size s.
# A status j means some trace of size j is absent; the final flag
# means the anchor side relevant at this particular tag is absent.
@lru_cache(None)
def fiber_record(F,s):
    hist=[Counter() for _ in range(3)]
    A=list(elems(F))
    for S in range(32):
        if S.bit_count()!=s:continue
        obs={a&S for a in A}
        miss=0
        for v in subs(S):
            if v not in obs:miss|=1<<v.bit_count()
        for side,absent in enumerate((False,S not in A,(31^S) not in A)):
            hist[side][miss|((1<<(s+1)) if absent else 0)]+=1
    return tuple(tuple(sorted(c.items())) for c in hist)
profiles={}
for F in families:
    rec=(F.bit_count(),tuple(fiber_record(F,s) for s in range(5)))
    profiles.setdefault(rec,F)
rec=list(profiles)
print("five-point antichains / distinct joint trace-anchor records",len(families),len(rec),flush=True)

def lp(j,N,heavy=None):
    T=(1<<j)-1
    tags=[t for t in range(16) if t!=T]
    def typ(x):
        if heavy is None:return ((x&T).bit_count(),(x&~T).bit_count())
        parts=(T&heavy,T&~heavy,heavy&~T,15&~(heavy|T))
        return tuple((x&a).bit_count() for a in parts)
    classes={}
    for t in tags:classes.setdefault(typ(t),[]).append(t)
    nv=0; eq=[]; ub=[]; obj={}
    def var():
        nonlocal nv
        x=nv;nv+=1
        return x
    probs={}
    size={}
    for ts in classes.values():
        ps={i:var() for i,(n,r) in enumerate(rec)
            if ts[0]!=heavy or n>=(N+14)//15}
        eq.append(({v:1 for v in ps.values()},1))
        for t in ts:probs[t]=ps
        for i,v in ps.items():size[v]=len(ts)*rec[i][0]
    eq.append((size,N))
    if heavy is not None:
        for ts in classes.values():
            if ts[0]==heavy:continue
            u={v:rec[i][0] for i,v in probs[ts[0]].items()}
            u.update({v:-rec[i][0] for i,v in probs[heavy].items()})
            ub.append((u,0))
    Iclasses={}
    for I in range(16):Iclasses.setdefault(typ(I),[]).append(I)
    for Is in Iclasses.values():
        I=Is[0]; s=4-I.bit_count()
        statuses={(u,a):var() for u in subs(I) for a in range(s+1)}
        na=var(); an=var()
        eq.append(({z:1 for z in [*statuses.values(),na,an]},1))
        obj[na]=comb(5,s)*len(Is)
        obj[an]=2*comb(5,s)*len(Is)
        # Within each class retain every distinct position relative to I.
        seen=set()
        for t in tags:
            side=1 if t==I else 2 if t==(15^I) else 0
            key=(typ(t),t&I,side)
            if key in seen:continue
            seen.add(key)
            event=[statuses[t&I,a] for a in range(s+1)]
            if side:event.append(na)
            # If statuses in E are assigned, an eligible local record
            # must have at least one of the corresponding event flags.
            for E in range(1,1<<len(event)):
                row={event[a]:comb(5,s) for a in elems(E)}
                for i,v in probs[t].items():
                    r=rec[i][1][s][side]
                    cnt=sum(c for mask,c in r if mask&E)
                    if cnt:row[v]=-cnt
                ub.append((row,0))
    def matrix(rows):
        I=[];J=[];V=[]
        for i,(d,_) in enumerate(rows):
            for j,a in d.items():
                I.append(i);J.append(j);V.append(a)
        return coo_matrix((V,(I,J)),shape=(len(rows),nv)).tocsr(),np.array([b for _,b in rows])
    A,b=matrix(ub); H,g=matrix(eq); c=np.zeros(nv)
    for v,w in obj.items():c[v]=w
    res=linprog(c,A_ub=A,b_ub=b,A_eq=H,b_eq=g,bounds=(0,1),method="highs")
    if not res.success:return str(res.message)
    # Certify a lower bound from integer dual multipliers, including
    # every residual reduced-cost error using 0<=variable<=1.
    scale=1000000
    y=np.minimum(0,np.rint(res.ineqlin.marginals*scale)).astype(np.int64)
    z=np.rint(res.eqlin.marginals*scale).astype(np.int64)
    red=c.astype(np.int64)*scale-A.T@y-H.T@z
    lower=int(b@y+g@z+np.minimum(red,0).sum())
    return -((-lower)//scale),round(res.fun,3)
for j in (0,1,2):
    for N in (86,90,96,102,108):
        print("root trace size / N / required / certified ceil and LP optimum",
              j,N,6*(N-84),lp(j,N),flush=True)
```
