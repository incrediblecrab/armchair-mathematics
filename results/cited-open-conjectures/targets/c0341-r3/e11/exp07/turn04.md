```python
import itertools as it
import operator
import time
from functools import reduce, lru_cache
from collections import Counter
import numpy as np

start=time.monotonic()
P=range(1,5)
M=[x for x in range(128) if x.bit_count()==3]
bit=((np.array(M)[:,None]>>np.arange(7))&1).astype(np.uint8)
pow8=np.array([8**i for i in range(16)],dtype=np.int64)
def good(x,y,z):
    return x+y+z<=9 and 2*max(x,y,z)<=x+y+z
def labels(x,y):
    r=(x&y).bit_count()
    return tuple(p for p in P if max(0,3-p)<=r<=4-p)
def key(a):
    w=sum((1<<i)*bit[v] for i,v in enumerate(a))
    return int(pow8[w].sum())
def bits(m):
    while m:
        z=m&-m;yield z.bit_length()-1;m-=z
def OR(a):
    return reduce(operator.or_,a,0)

# A gap is an ordered pair (top rim terminal, bottom rim terminal).
# A two-gap metric is (left internal, right internal, cross 00,01,10,11).
edges=((0,1),(2,3),(0,2),(0,3),(1,2),(1,3))
D={}
for y in (56,25,11,7):
    for z,w in it.product(range(35),repeat=2):
        a=(M.index(7),M.index(y),z,w)
        D.setdefault(key(a),a)
keys=np.array(sorted(D),dtype=np.int64)
A=[D[int(k)] for k in keys]
N=len(A)
# All labelled rim assignments map to a color-permutation orbit.
oid=np.empty((35,35,35,35),dtype=np.uint16)
part=2*bit[:,None,None,:]+4*bit[None,:,None,:]+8*bit[None,None,:,:]
for x in range(35):
    kk=pow8[part+bit[x]].sum(axis=-1)
    ids=np.searchsorted(keys,kk)
    assert np.array_equal(keys[ids],kk)
    oid[x]=ids
L=[[labels(x,y) for y in M] for x in M]
def ti(t):
    return sum((p-1)<<(2*i) for i,p in enumerate(t))
T=sorted(it.product(P,repeat=4),key=ti)
fixedsp=OR(1<<j for j,t in enumerate(T) if t[0]==t[2]==4)
base={}
ext=[]
for h,a in enumerate(A):
    for q in it.product(*(L[a[i]][a[j]] for i,j in edges)):
        base[q]=base.get(q,0)|(1<<h)
    ext.append(OR(1<<ti(t) for s in range(35)
                  for t in it.product(*(L[v][s] for v in a))))
Q=[];R1=[];RF=[];legal=[]
for q in it.product(P,repeat=6):
    a,b,u,v,w,x=q
    if not all(good(*t) for t in [(a,u,w),(a,v,x),(b,u,v),(b,w,x)]):continue
    m=OR(1<<j for j,t in enumerate(T) if all(good(d,t[i],t[k]) for d,(i,k) in zip(q,edges)))
    Q.append(q);legal.append(m)
    hs=list(bits(base[q]))
    R1.append(OR(1<<h for h in hs if not m&~ext[h]))
    f=m&fixedsp if u==1 else 0
    RF.append(OR(1<<h for h in hs if not f&~ext[h]) if f else 0)
print("four-terminal orbits, metrics, fixed-compatible metrics:",N,len(Q),sum(bool(x) for x in RF),flush=True)

# J[i][j] = all exterior two-gap orbits attainable by concatenating
# two segments of orbits i,j. Enumerate all 1225 possible middle gaps for
# each outside representative, exactly (no independent choice of permutations).
J=[[0]*N for _ in A]
for h,(a,b,c,d) in enumerate(A):
    k=oid[a,b].astype(np.int32)*N+oid[:,:,c,d]
    for v in np.unique(k):
        i,j=divmod(int(v),N);J[i][j]|=1<<h

by_left={d:[j for j,q in enumerate(Q) if q[0]==d] for d in P}
by_ends={(a,c):[(j,q[2:]) for j,q in enumerate(Q) if q[:2]==(a,c)]
         for a,c in it.product(P,repeat=2)}
gp={(u,v):sum(1<<x for x in P if good(u,v,x)) for u,v in it.product(P,repeat=2)}
@lru_cache(None)
def ends(a,c,m,n,o,p):
    return tuple(j for j,(i,k,l,r) in by_ends[a,c]
                 if (m>>i)&(n>>k)&(o>>l)&(p>>r)&1)

# Precompute every eligible completed 6-terminal metric, retaining its
# three induced two-gap metrics. The eight cross triangles have one
# vertex in each gap; all other triangles are checked within Q.
joins=[[] for q in Q]
n6=0
for i,(a,b,u,v,w,x) in enumerate(Q):
    for j in by_left[b]:
        _,c,y,z,s,t=Q[j]
        ks=ends(a,c,gp[u,y]&gp[v,s],gp[u,z]&gp[v,t],
                    gp[w,y]&gp[x,s],gp[w,z]&gp[x,t])
        if ks:
            joins[i].append((j,ks));n6+=len(ks)
print("eligible ordered six-terminal metrics",n6,"elapsed",round(time.monotonic()-start,1),flush=True)

# Robust segment law: an exterior orbit is retained only if it extends
# to every eligible metric on the intervening gap, with both subsegments
# robust. Each outside orbit includes all its actual color permutations.
def concat(S,T):
    tlist=[list(bits(t)) for t in T]
    move=[[OR(row[h] for h in hh) for hh in tlist] for row in J]
    out=[base[q] for q in Q]
    for i,job in enumerate(joins):
        rows=[move[h] for h in bits(S[i])]
        for j,ks in job:
            m=OR(r[j] for r in rows)
            for k in ks:out[k]&=m
    return out
def stats(name,S):
    print(name,"min,max",min(x.bit_count() for x in S),max(x.bit_count() for x in S),
          "empty",sum(not x for x in S),"fixed-compatible disjoint",
          sum(bool(f) and not (f&x) for f,x in zip(RF,S)),flush=True)
stats("one",R1)
R2=concat(R1,R1);stats("two",R2)
R4=concat(R2,R2);stats("four balanced",R4)
R3=concat(R1,R2);stats("three",R3)
R4b=concat(R1,R3)
# Alternative parenthesizations give extra universally successful orbits.
# Include reflected three-column and four-column segment strategies too.
qi={q:j for j,q in enumerate(Q)}
rev=[qi[b,a,u,w,v,x] for a,b,u,v,w,x in Q]
rh=[int(oid[c,d,a,b]) for a,b,c,d in A]
def reflect(S):
    return [OR(1<<rh[h] for h in bits(S[rev[j]])) for j in range(len(Q))]
R3=[x|y for x,y in zip(R3,reflect(R3))]
R4b=concat(R1,R3)
R4=[x|y|z for x,y,z in zip(R4,R4b,reflect(R4b))]
stats("four union",R4)
bad=[j for j,(x,f) in enumerate(zip(R4,RF)) if f and not (x&f)]
print("fixed-column closure failure metrics",len(bad),"examples", [Q[j] for j in bad[:12]])
print("fixed closure common-orbit histogram",
      sorted(Counter((f&x).bit_count() for x,f in zip(R4,RF) if f).items()))
print("elapsed",round(time.monotonic()-start,1))
```
