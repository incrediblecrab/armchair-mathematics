```python
from pathlib import Path
import sys, time
work = Path("/tmp/sevenholes-z4xkysb9")
src = r'''
from itertools import combinations_with_replacement, combinations
from functools import lru_cache
from collections import Counter
from math import gcd

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def prim(v):
    g=gcd(*v)
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)
def eg(a,b):
    if b==0: return abs(a), (1 if a>=0 else -1), 0
    g,x,y=eg(b,a%b)
    return g,y,x-(a//b)*y

@lru_cache(None)
def frame(v):
    # Unimodular columns: v*C = (gcd(v),0,...,0).
    d=len(v)
    C=[tuple(int(i==j) for i in range(d)) for j in range(d)]
    a=v[0]
    for j in range(1,d):
        b=v[j]
        if not b: continue
        g,x,y=eg(a,b)
        c,e=C[0],C[j]
        C[0]=tuple(x*i+y*k for i,k in zip(c,e))
        C[j]=tuple((-b//g)*i+(a//g)*k for i,k in zip(c,e))
        a=g
    if a<0: C[0]=tuple(-i for i in C[0])
    return tuple(C)

eye=((1,0,0),(0,1,0),(0,0,1))
@lru_cache(None)
def normals(U):
    if not U: return eye
    if len(U)==3: return ()
    if len(U)==1: return frame(prim(U[0]))[1:]
    (a,b,c),(e,f,g)=U
    return (prim((b*g-c*f,c*e-a*g,a*f-b*e)),)

def flatkey(F):
    q,b,U=F
    N=normals(U)
    v=tuple(dot(b,w)%q for w in N)
    h=gcd(q,*v)
    return N,q//h,tuple(x//h for x in v)

def templates():
    # A labelled point is (constant numerator, coefficients of 3 parameters).
    for p,q,r in [(5,1,1),(4,2,1),(3,3,1),(3,2,2)]:
        yield str((p,q,r)),1,tuple((0,(i,int(j==1),int(j==2)))
                                    for j,l in enumerate((p,q,r)) for i in range(l))
    yield 'cycle4',4,tuple([(i,(0,0,0)) for i in range(4)]+[(0,v) for v in eye])
    yield 'cycle3',3,tuple([(i,(0,0,0)) for i in range(3)]+
                          [(0,eye[0]),(1,eye[0]),(0,eye[1]),(0,eye[2])])

def restrict(q0,D,F):
    q,b,U=F
    return tuple(((c*(q//q0)+dot(v,b))%q,tuple(dot(v,u) for u in U)) for c,v in D)

def equations(q,L,level):
    sums=set()
    for I in combinations_with_replacement(range(7),level):
        sums.add((sum(L[i][0] for i in I)%q,tuple(map(sum,zip(*(L[i][1] for i in I))))))
    eq=set()
    for (a,A),(b,B) in combinations(sums,2):
        v=tuple(x-y for x,y in zip(A,B))
        if not any(v): continue
        c=(a-b)%q
        if next(x for x in v if x)<0: v=tuple(-x for x in v); c=(-c)%q
        eq.add((c,v))
    return eq

def children(q0,F,L,level):
    q,b,U=F
    for c,v in equations(q,L,level):
        g=gcd(*v)
        C=frame(v)
        def lift(col):
            return tuple(sum(u[i]*j for u,j in zip(U,col)) for i in range(3))
        V=tuple(lift(col) for col in C)
        for j in range(g):
            Q=q*g
            B=tuple((g*i+(j*q-c)*w)%Q for i,w in zip(b,V[0]))
            h=gcd(Q//q0,*B)
            yield Q//h,tuple(i//h for i in B),V[1:]

def diff_signature(q,L):
    ids={}
    return tuple(tuple(ids.setdefault(((a-b)%q,tuple(x-y for x,y in zip(A,B))),len(ids))
                       for b,B in L) for a,A in L)

@lru_cache(None)
def coarse(diff):
    # Block i is D-D[i], one of the seven blocks through the anchor point 0.
    # Within block i its point labelled j is the difference D[j]-D[i].
    cols=[set(row) for row in diff]
    P=[None]*128
    P[0]=set(range(50))  # sentinel containing all actual difference labels
    counts=[1000]*128
    anchors=set()
    for h in range(1,128):
        b=h&-h
        j=b.bit_length()-1
        P[h]=P[h^b]&cols[j]
        k=counts[h]=len(P[h])
        if k>=2:
            I=tuple(i for i in range(7) if diff[j][i] in P[h])
            assert len(I)==k
            anchors.add(I)
    if counts[-1]>1: return ()  # a periodic 7-set is a single subgroup coset
    overlap=[[sum(1<<j for j in range(7) if diff[j][i] in {row[l] for row in diff})
              for l in range(7)] for i in range(7)]
    large=[]
    for I in sorted(anchors):
        k=len(I)
        E=[j for j,v in enumerate(counts) if v>=k]
        if k*len(E)<129: continue
        total=0
        for p,i in enumerate(I):
            old=[overlap[i][l] for l in I[:p]]
            total+=sum(all(j&~v for v in old) for j in E)
        if total>=129: large.append((I,total))
    return tuple(large)

def enumerate_flats(q0,D,level=2,root=None,skip=None):
    if root is None: root=(q0,(0,0,0),eye)
    todo=[root]
    seen={flatkey(root)}
    while todo:
        F=todo.pop()
        L=restrict(q0,D,F)
        if len(set(L))!=7: continue
        if skip and skip(F,L): continue
        yield F,L
        if F[2]:
            for f in children(q0,F,L,level):
                key=flatkey(f)
                if key not in seen:
                    seen.add(key); todo.append(f)
'''
(work/"flats.py").write_text(src)
sys.path.insert(0,str(work))
from flats import *
import pickle
tic=time.monotonic()
for name,q0,D in templates():
    counts=Counter()
    live=[]
    for F,L in enumerate_flats(q0,D):
        d=len(F[2])
        counts[d]+=1
        pools=coarse(diff_signature(F[0],L))
        if pools: live.append((F,pools))
    with (work/("flats-"+name)).open("wb") as f: pickle.dump(live,f)
    print(name,"distinct-point two-sum strata by dimension",dict(sorted(counts.items())),
          "needing triple-sum refinement",dict(sorted(Counter(len(F[2]) for F,_ in live).items())),
          "largest exact anchor union",max((z for _,p in live for _,z in p),default=0),
          "elapsed",round(time.monotonic()-tic,2),flush=True)
```
