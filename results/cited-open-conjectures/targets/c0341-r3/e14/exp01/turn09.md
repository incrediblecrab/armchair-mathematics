```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools as it, math, time
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Exhaustively price against the 7/3 threshold on one six-unit orbit:
# reuse each exact rational coloring on every uncovered profile it certifies.
start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
s = 9802
J = [i for i in range(30) if not (s>>i)&1]
n = len(J)
assert n==24 and nx.check_planarity(G)[0]
C = set()
def visit(P):
    for w in G[P[-1]]:
        if w<=P[0] or w in P or any(G.has_edge(w,u) for u in P[1:-1]): continue
        Q = P+[w]
        if len(Q)>=3 and G.has_edge(w,Q[0]):
            C.add(tuple(sorted(ix[tuple(sorted(e))] for e in zip(Q,Q[1:]+Q[:1]))))
        elif len(Q)<7: visit(Q)
for v in G: visit([v])
bad = set()
why = defaultdict(set)
for I in C:
    for m in (3,5,7):
        for cuts in it.combinations(range(1,m),len(I)-1):
            ls = [v-u for u,v in zip((0,)+cuts,cuts+(m,))]
            a = [{1:4,2:1,3:3,4:2,5:2}[v] for v in ls]
            if any((s>>i)&1 and l!=4 for i,l in zip(I,a)): continue
            extra = [i for i,l in zip(I,a) if l==4 and not (s>>i)&1]
            term = tuple((i,l) for i,l in zip(I,a) if l!=4)
            if not extra: bad.add(term)
            if len(extra)==1: why[extra[0]].add(term)

links = {i:set() for i in J}
def link(q):
    for i in q: links[i].update(set(q)-{i})
for t in bad: link([i for i,l in t])
for i,ts in why.items():
    for t in ts: link([i]+[j for j,l in t])
picked = set(); order = []
while len(order)<n:
    def score(i):
        new = picked|{i}
        return sum(bool(links[j]-new) for j in new),-len(links[i]&picked),len(links[i]),i
    v = min(set(J)-picked,key=score); order.append(v); picked.add(v)
pos = {i:j for j,i in enumerate(order)}
row = [(n,0,0,0),(n,1,1,1)]
@lru_cache(None)
def node(k,a,b,c):
    if a==b==c: return a
    row.append((k,a,b,c)); return len(row)-1
@lru_cache(None)
def neg(a):
    if a<2: return 1-a
    k,x,y,z = row[a]; return node(k,neg(x),neg(y),neg(z))
@lru_cache(None)
def meet0(a,b):
    if a==0: return 0
    if a==1 or a==b: return b
    ka,*ra=row[a]; kb,*rb=row[b]; k=min(ka,kb)
    if ka>k: ra=[a]*3
    if kb>k: rb=[b]*3
    return node(k,*(meet(x,y) for x,y in zip(ra,rb)))
def meet(a,b): return meet0(min(a,b),max(a,b))
@lru_cache(None)
def cube(term):
    a=1
    for k,l in sorted(((pos[i],l) for i,l in term),reverse=True):
        r=[0,0,0]; r[l-1]=a; a=node(k,*r)
    return a
def avoids(terms):
    a=1
    for b in sorted((cube(t) for t in terms),key=lambda x:-row[x][0]):
        a=meet(a,neg(b))
    return a
root=avoids(bad)
for i in J:
    root=meet(root,neg(meet(cube(((i,3),)),avoids(why[i]))))
@lru_cache(None)
def count(a):
    if a<2: return a
    k,*r=row[a]
    return sum(3**(row[b][0]-k-1)*count(b) for b in r)
N=3**row[root][0]*count(root)
assert N==648602
tab=np.array(row,dtype=np.int32)
cnt=np.array([count(i) for i in range(len(row))],dtype=np.int64)
pow3=3**np.arange(n+1,dtype=np.int64)
O=np.zeros(N,np.uint32); T=O.copy()
for off in range(0,N,65536):
    rank=np.arange(off,min(off+65536,N),dtype=np.int64)
    state=np.full(len(rank),root,np.int32)
    one=O[off:off+len(rank)]; three=T[off:off+len(rank)]
    for k,i in enumerate(order):
        a,b,c=(np.where(tab[state,0]==k,tab[state,j],state) for j in (1,2,3))
        ca=cnt[a]*pow3[tab[a,0]-k-1]; cb=cnt[b]*pow3[tab[b,0]-k-1]
        f=rank<ca; g=rank>=ca+cb
        one[f]|=np.uint32(1<<i); three[g]|=np.uint32(1<<i)
        rank-=np.where(f,0,np.where(g,ca+cb,ca))
        state=np.where(f,a,np.where(g,c,b))
    assert np.all(rank==0) and np.all(state==1)
print("exact blocker list",s,N,"MDD nodes",len(row),"seconds",round(time.monotonic()-start,1),flush=True)

M=np.arange(4096)
for i,(u,v) in enumerate(E):
    if (s>>i)&1: M=M[((M>>u)&(M>>v)&1)==0]
V=np.asarray([(M>>v)&1 for v in range(12)],dtype=np.int8)
D=np.asarray([V[E[i][0]]*V[E[i][1]] for i in J],dtype=np.int8)
eq=np.vstack((np.ones(len(M),dtype=np.int8),V))
h=np.r_[7,np.full(12,3)]
A=np.vstack((-D,D))
rng=np.random.default_rng(180921)
jbits=np.array([1<<i for i in J],dtype=np.uint32)

def exact_box(one,three,preferred):
    p=np.where(one&jbits,1,np.where(three&jbits,3,2))
    b=np.r_[p-3,4-p]
    # At p=1 or 3, reward the overlap that also supports label 2.
    # At p=2, prefer the overlap supporting a nearby uncovered profile.
    sign=np.where(p==1,-1,np.where(p==3,1,preferred))
    for attempt in range(4):
        coeff=sign*rng.integers(30,101,size=n)
        lp=linprog(-(coeff@D),A_ub=A,b_ub=b,A_eq=eq,b_eq=h,method="highs-ds")
        if not lp.success:
            return None,("LP status",lp.status,lp.message)
        ii=np.flatnonzero(lp.x>1e-10)
        for cap in (1024,32768,1048576):
            fs=[F(float(lp.x[i])).limit_denominator(cap) for i in ii]
            den=math.lcm(*(x.denominator for x in fs))
            ns=[x.numerator*(den//x.denominator) for x in fs]
            if sum(ns)!=7*den or min(ns)<0: continue
            y=np.array(ns,dtype=np.int64 if 7*den<10**16 else object)
            if any(int(v)!=int(t)*den for v,t in zip(eq[:,ii]@y,h)): continue
            r=[int(v) for v in D[:,ii]@y]
            if not all((3-int(q))*den<=v<=(4-int(q))*den for q,v in zip(p,r)): continue
            forbidden=tuple(np.uint32(sum(1<<i for i,v in zip(J,r)
                                            if not (3-q)*den<=v<=(4-q)*den)) for q in (1,2,3))
            return forbidden,None
    return None,("no exact primal recovered",)

# Vectorized coverage is exact: each label is accepted precisely on its
# verified interval, independently of other branches once terminal sets are fixed.
U=np.uint32(sum(1<<i for i in J))
steps=0; nonempty=0; failures=[]; unresolved=0
while len(O) and time.monotonic()-start<275:
    pivot=int(rng.integers(len(O)))
    one,three=O[pivot],T[pivot]
    sample=rng.integers(len(O),size=min(96,len(O)))
    osamp,tsamp=O[sample],T[sample]
    # Prefer label 1/3 according to local frequency among low-conflict samples.
    distances=[(int(o&three)|int(t&one)).bit_count() for o,t in zip(osamp,tsamp)]
    sel=np.argsort(distances)[:16]
    ofreq=np.count_nonzero(osamp[sel,None]&jbits,axis=0)
    tfreq=np.count_nonzero(tsamp[sel,None]&jbits,axis=0)
    preferred=np.where(ofreq+rng.random(n)>=tfreq,1,-1)
    box,err=exact_box(one,three,preferred)
    if box is None:
        p=''.join('4' if s>>i&1 else '1' if int(one)>>i&1 else
                  '3' if int(three)>>i&1 else '2' for i in range(30))
        failures.append((p,err)); unresolved+=1
        O=np.delete(O,pivot); T=np.delete(T,pivot)
        if len(failures)>=5: break
        continue
    f1,f2,f3=box
    left=((O&f1)|((U^(O|T))&f2)|(T&f3))!=0
    assert not left[pivot]
    O,T=O[left],T[left]
    steps+=1
    if steps in (1,10,50,100,300,1000,3000,10000) or not len(O):
        print("rational colorings",steps,"certified",N-len(O)-unresolved,
              "of",N,"seconds",round(time.monotonic()-start,1),flush=True)
print("END",s,"threshold-certified",N-len(O)-unresolved,"unpriced",len(O)+unresolved,
      "exact boxes",steps,"noncertificate cases",failures,flush=True)
```
