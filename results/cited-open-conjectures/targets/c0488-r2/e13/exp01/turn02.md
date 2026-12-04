```python
from math import comb
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# First test the more restrictive plane case: neither restricted quadric
# shares a line with F|plane. A survivor here also survives if this
# coprimality assumption is dropped. All four linear factors are labelled.
def ci(*ds):
    h = (1,)
    for d in ds:
        h = tuple(sum(h[max(0,i-d+1):i+1]) for i in range(len(h)+d-1))
    return h

@lru_cache(None)
def mac(i,n):
    if not n:
        return 0
    if i == 0:
        return 4
    a = 0
    for j in range(i,0,-1):
        if not n:
            break
        k = j
        while comb(k+1,j) <= n:
            k += 1
        n -= comb(k,j)
        a += comb(k+1,j+1)
    return a - (i>=3)

pool = IDPool(start_from=2)
s = Solver(name='cadical195')
s.add_clause([1])

def clause(*ls):
    a = set(ls)-{-1}
    if 1 not in a and not any(-x in a for x in a):
        s.add_clause(list(a))

def bit(p,i,k):
    if k <= 0:
        return 1
    if not 0 <= i < len(p) or k > len(p[i]):
        return -1
    return p[i][k-1]

def dual(p):
    return tuple(tuple(-x for x in reversed(row)) for row in reversed(p))

def admissible(p):
    for i,row in enumerate(p[:-1]):
        for n in range(len(row)+1):
            clause(bit(p,i,n+1),-bit(p,i+1,mac(i,n)+1))

def profile(C):
    p = tuple(tuple(pool.id() for _ in range(n)) for n in C)
    for row in p:
        for x,y in zip(row,row[1:]):
            clause(-y,x)
    admissible(p)
    admissible(dual(p))
    return p

def le(p,q):
    for i,row in enumerate(p):
        for k,x in enumerate(row,1):
            clause(-x,bit(q,i,k))

def width(p,i):
    return len(p[i]) if 0<=i<len(p) else 0

def split(p,a,b,shift):
    for i in range(max(len(p),len(a),len(b)+shift)):
        j=i-shift
        for x in range(width(a,i)+1):
            for y in range(width(b,j)+1):
                clause(-bit(a,i,x),-bit(b,j,y),bit(p,i,x+y))
                clause(bit(a,i,x+1),bit(b,j,y+1),-bit(p,i,x+y+1))

def fixed(p,i,n):
    clause(bit(p,i,n))
    clause(-bit(p,i,n+1))

E,C = ci(3,4,4,4),ci(2,3,4,4)
D = {n:ci(n,3,4) for n in range(1,5)}
pair = (3,12)

def subsets(m):
    return [v for v in range(1,16) if v&m==v]

# E(u,v) = plane ring / ((plane ideal : product(u)) + (product(v))).
def intervals(mask):
    P = {(u,v):profile(D[v.bit_count()]) for u in [0]+subsets(mask)
         for v in subsets(mask^u)}
    for (u,v),p in P.items():
        for w in subsets(v):
            if w!=v:
                split(p,P[u,w],P[u|w,v^w],w.bit_count())
                le(P[u,w],p)
        for t in subsets(u):
            le(p,P[u^t,v])
    return P

J = profile(E)
K = dual(J)
for i,n in enumerate((1,4,10,19)):
    fixed(J,i,n)
clause(-bit(J,4,17))
clause(bit(K,7,12))
s.append_formula(CardEnc.equals(lits=[x for row in J[4:] for x in row],
                                bound=101-34,vpool=pool,
                                encoding=EncType.totalizer).clauses)

tj = [profile(C),profile(C)]
bj = [profile(C),profile(C)]
tk = [dual(bj[1-i]) for i in range(2)]
bk = [dual(tj[1-i]) for i in range(2)]

def plane_system(h,tr,co):
    P = intervals(15)
    B = [intervals(pair[1-i]) for i in range(2)]
    hl = profile(E)                   # ideal : plane equation
    tl = [profile(C) for _ in pair]   # (ideal + Qi) : plane equation
    bl = [profile(C) for _ in pair]   # (ideal : Qi) : plane equation
    lt = [profile(C) for _ in pair]   # (ideal : plane equation) + Qi
    split(h,P[0,15],hl,1)
    le(hl,h)
    for i,m in enumerate(pair):
        other = pair[1-i]
        split(h,tr[i],co[i],2)
        le(co[i],tr[1-i])
        split(tr[i],P[0,m],tl[i],1)
        split(co[i],B[i][0,other],bl[i],1)
        split(hl,lt[i],bl[i],2)      # colons commute
        le(tl[i],tr[i])
        le(bl[i],co[i])
        le(tl[i],lt[i])
        le(lt[i],tr[i])
        le(bl[i],tl[1-i])
        for (u,v),p in B[i].items():
            le(P[m|u,v],p)
            le(p,P[u,v])
    return hl,tl,bl,P,B,lt

X = plane_system(J,tj,bj)
Y = plane_system(K,tk,bk)

# For dual quotients q,q* of G, multiplication by the same plane
# equation on G has rank >= rank on q + rank on its dual submodule.
# Use the actual numerical ambient ranks, with all plane splits imposed.
def const(C):
    return tuple((1,)*n for n in C)
Z = plane_system(const(E),[const(C)]*2,[const(C)]*2)
def rankbound(a,b,g):
    t = len(g)-2
    for i in range(t+1):
        j=t-i
        for x in range(width(a,i)+1):
            for y in range(width(b,j)+1):
                clause(-bit(a,i,x),-bit(b,j,y),bit(g,i,x+y))
def equal_rows(a,i,b,j):
    for k in range(1,max(width(a,i),width(b,j))+1):
        clause(-bit(a,i,k),bit(b,j,k))
        clause(-bit(b,j,k),bit(a,i,k))
for g in [Z[0]]+Z[1]+Z[2]:
    for i in range(len(g)):
        equal_rows(g,i,g,len(g)-2-i)
rankbound(X[0],Y[0],Z[0])
for i in range(2):
    rankbound(X[1][i],Y[2][1-i],Z[1][i])
    rankbound(X[2][i],Y[1][1-i],Z[2][i])

def value(p,pos):
    return tuple(sum((x in pos) if x>0 else (-x not in pos) for x in row)
                 for row in p)
start = monotonic()
dist = Counter()
print("variables, clauses:",pool.top,s.nof_clauses(),flush=True)
while monotonic()-start < 220 and s.solve():
    pos = {x for x in s.get_model() if x>0}
    h = value(J,pos)
    dist[h[4]] += 1
    if sum(dist.values())==1:
        print("first numerical witness:",flush=True)
        for name,p in [('J',J),('K',K),('J trace1',tj[0]),('J colon1',bj[0]),
                       ('J trace2',tj[1]),('J colon2',bj[1]),
                       ('J plane',X[3][0,15]),('K plane',Y[3][0,15]),
                       ('J:plane',X[0]),('K:plane',Y[0]),
                       ('CI plane',Z[3][0,15])]:
            print(name,value(p,pos),flush=True)
    s.add_clause([x for i,n in enumerate(h) for x in
                  (-bit(J,i,n),bit(J,i,n+1)) if x!=-1])
print("distinct full profiles by h_J(4):",sorted(dist.items()),
      "exhausted:",monotonic()-start<220,flush=True)
```
