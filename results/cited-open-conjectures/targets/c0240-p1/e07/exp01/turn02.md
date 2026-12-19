```python
from pathlib import Path

src = r'''
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd
from pickle import dump, load

def eg(a,b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g,x,y = eg(b,a%b)
    return g,y,x-(a//b)*y

def parts(n,k,lo=1):
    if k==0:
        if n==0: yield ()
        return
    for i in range(lo,n//k+1):
        for p in parts(n-i,k-1,i):
            yield (i,)+p

# A model (m,X) has rows (integer free coefficients, constant numerator mod m).
def roots(edges):
    paths = 9-edges
    for cyc,order in [(0,1)]+[(c,o) for o in range(3,edges+1)
                              for c in range(1,edges//o+1)]:
        for pp in parts(9-cyc*order, paths):
            lens = (order,)*cyc + pp
            dim = len(lens)-1 + (cyc==0)
            X = []
            for j,L in enumerate(lens):
                for i in range(L):
                    v = [0]*dim
                    if not cyc: v[0] = i
                    if j: v[j-1+(cyc==0)] = 1
                    X.append(tuple(v)+(i%order,))
            yield (cyc,order,pp),(order,tuple(X))

def det(A):
    if len(A)==0: return 1
    if len(A)==1: return A[0][0]
    if len(A)==2: return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in A[1:]])
               for i,a in enumerate(A[0]) if a)

@lru_cache(maxsize=16384)
def wedge(V):
    d=len(V[0])
    W={I:det([V[i] for i in I]) for I in combinations(range(len(V)),d)}
    g=gcd(*W.values())
    if next(x for x in W.values() if x)<0: g=-g
    W={I:w//g for I,w in W.items()}
    Jlist=[]
    for J in combinations(range(len(V)),d+1):
        Jlist.append(tuple((i,(-1)**k*W[J[:k]+J[k+1:]])
                          for k,i in enumerate(J) if W[J[:k]+J[k+1:]]))
    return tuple(W.values()),tuple(Jlist)

def flatkey(m,X):
    W,J=wedge(tuple(v[:-1] for v in X))
    C=tuple(sum(a*X[i][-1] for i,a in row)%m for row in J)
    g=gcd(m,*C)
    return W,m//g,tuple(c//g for c in C)

def projections(v):
    # Right unimodular transformation taking the row v to (g,0,...,0).
    d=len(v)
    cols=[tuple(int(i==j) for i in range(d)) for j in range(d)]
    a=v[0]
    if a<0: a=-a; cols[0]=tuple(-x for x in cols[0])
    for j in range(1,d):
        b=v[j]
        if not b: continue
        g,s,t=eg(a,b)
        u,w=cols[0],cols[j]
        cols[0]=tuple(s*x+t*y for x,y in zip(u,w))
        cols[j]=tuple((-b//g)*x+(a//g)*y for x,y in zip(u,w))
        a=g
    return a,cols

def cut(m,X,h):
    v,c=h[:-1],h[-1]
    g,cols=projections(v)
    M=m*g
    rows=[tuple(sum(a*b for a,b in zip(col,row)) for col in cols) for row in X]
    for j in range(g):
        z=j*m-c
        C=tuple((q[0]*z+row[-1]*g)%M for q,row in zip(rows,X))
        den=gcd(M,*C)
        yield M//den,tuple(q[1:]+(a//den,) for q,a in zip(rows,C))

def walls(m,X,degree):
    sums=set()
    for I in combinations_with_replacement(range(len(X)),degree):
        r=tuple(map(sum,zip(*(X[i] for i in I))))
        sums.add(r[:-1]+(r[-1]%m,))
    out=set()
    for a,b in combinations(sorted(sums),2):
        v=tuple(y-x for x,y in zip(a,b))
        if any(v[:-1]): out.add(v[:-1]+(v[-1]%m,))
    return out

SUB=[]
for a in range(512):
    q=a; b=0
    while q:
        if q&(q-1): b|=1<<q
        q=(q-1)&a
    SUB.append(b)
ALL=SUB[511]

@lru_cache(maxsize=32768)
def bound(masks):
    # E[j] encodes subsets of size at least 2 with >=j extra placements.
    E=[ALL]+[0]*9
    for M in masks:
        b=SUB[M]
        j=1
        while b:
            old=E[j]
            E[j]=old|b
            b&=old
            j+=1
    upper=0
    for k in range(2,10):
        if not E[k-1]: break
        exact=E[k-1]&~E[k]
        if not exact: continue
        # A non-singleton minimizing anchor exists if the family has a pair:
        # singleton placement count is nine, and a superset has no more.
        lower=2
        while not exact&BY_SIZE[lower]: lower+=1
        upper=max(upper,k*(10+E[k-1].bit_count())-(k-1)*(1<<lower))
    return upper

BY_SIZE=[sum(1<<a for a in range(512) if a.bit_count()==j) for j in range(10)]

def overlap(m,X):
    R={}
    if len(X[0])==1:
        x=[v[0] for v in X]
        for i,a in enumerate(x):
            bit=1<<i
            for b in x:
                if a!=b:
                    h=(a-b)%m
                    R[h]=R.get(h,0)|bit
    else:
        for i,a in enumerate(X):
            for j,b in enumerate(X):
                if i==j: continue
                v=tuple(x-y for x,y in zip(a,b))
                h=v[:-1]+(v[-1]%m,)
                R[h]=R.get(h,0)|(1<<i)
    return R

@lru_cache(maxsize=128)
def units(n):
    return [i for i in range(1,n) if gcd(i,n)==1]

def affine(n,D):
    return min(tuple(sorted(a*(x-t)%n for x in D)) for a in units(n) for t in D)

def arrange(root,degree,visit):
    seen=set()
    def walk(m,X):
        if len(set(X))!=len(X): return
        d=len(X[0])-1
        key=flatkey(m,X) if d else (m,X)
        if key in seen: return
        seen.add(key)
        descend=visit(m,X,d)
        if d and descend is not False:
            for h in walls(m,X,degree):
                for M,Y in cut(m,X,h):
                    walk(M,Y)
    walk(*root)
'''
Path("nine_torus.py").write_text(src)
from nine_torus import *
survpos=[]
survpts=set()
tot=Counter()
for tag,root in roots(7):
    count=Counter()
    def visit(m,X,d):
        count[d,False]+=1
        R=overlap(m,X)
        ub=bound(tuple(sorted(v for v in R.values() if v.bit_count()>=2)))
        if ub>=513:
            count[d,True]+=1
            if d:
                survpos.append((tag,(m,X),ub))
            else:
                D=tuple(sorted(v[-1] for v in X))
                survpts.add((m,D))
    arrange(root,2,visit)
    tot.update(count)
    print(tag, sorted(count.items()),flush=True)
points7=sorted({(m,affine(m,D)) for m,D in survpts})
with open("nine_seven.pkl","wb") as f: dump((survpos,points7),f)
print("seven-edge labelled strata (all and passing), by dimension:",sorted(tot.items()))
print("passing positive-dimensional strata / inequivalent points:",len(survpos),len(points7))
print("point moduli:",sorted(Counter(m for m,D in points7).items()))
```
