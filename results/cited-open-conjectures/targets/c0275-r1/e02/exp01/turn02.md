```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import prod

# The nine-element Ringel seed from the research log, relabeled 0,...,8.
# Take g=0 and add 9=[1+,0+], 10=[2+,0+] by lexicographic extension.
seed = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
assert len(seed) == 84
ch = {k: 1 if s == "+" else -1 for k,s in zip(combinations(range(9),3), seed)}
def chi(a,b,c):
    if len({a,b,c}) < 3: return 0
    return (-1)**((a>b)+(a>c)+(b>c))*ch[tuple(sorted((a,b,c)))]
for new,e in [(9,1),(10,2)]:
    for i,j in combinations(range(new),2):
        ch[i,j,new] = chi(i,j,e) or chi(i,j,0)

E = tuple(range(11))
I = frozenset(E[1:])
g = frozenset({0})
for a in E:
    for b,c,d,e in combinations([i for i in E if i!=a],4):
        v = (chi(a,b,c)*chi(a,d,e), -chi(a,b,d)*chi(a,c,e),
             chi(a,b,e)*chi(a,c,d))
        assert not any(v) or min(v)<0<max(v)

def le(s,t): return all(x==0 or x==y for x,y in zip(s,t))
def comp(s,t): return tuple(x or y for x,y in zip(s,t))
def cut(s,J): return tuple(s[i] for i in J)
def zeros(s): return frozenset(i for i in E if s[i]==0)
coc = set()
for i,j in combinations(E,2):
    v = tuple(chi(i,j,k) for k in E)
    coc.update((v,tuple(-x for x in v)))
L = {(0,)*len(E)}
todo = list(L)
while todo:
    s = todo.pop()
    for c in coc:
        v = comp(s,c)
        if v not in L:
            L.add(v)
            todo.append(v)
inf = [x for x in L if x[0]==0]
finite = [x for x in L if x[0]==1]

@lru_cache(None)
def rank(S):
    if len(S)<=2: return len(S)
    return 3 if any(chi(*c) for c in combinations(sorted(S),3)) else 2
assert all(rank(zeros(s))==len(zeros(s)) for s in finite)

@lru_cache(None)
def beta(A,J):
    # beta of (M|A)/J, including the loop convention by subset cancellation.
    r = rank(A)-rank(J)
    if r==0: return 0
    h = sorted(A-J)
    return (-1)**(r-1)*sum((-1)**k*(rank(A)-rank(J|frozenset(x)))
                            for k in range(len(h)+1) for x in combinations(h,k))

def det(A):
    if not A: return 1
    a = [list(row) for row in A]
    n,prev,sign = len(a),1,1
    for k in range(n-1):
        if not a[k][k]:
            p = next((p for p in range(k+1,n) if a[p][k]),None)
            if p is None: return 0
            a[k],a[p] = a[p],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            v = a[i][k]
            for j in range(k+1,n):
                a[i][j] = (pivot*a[i][j]-v*a[k][j])//prev
        prev = pivot
    return sign*a[-1][-1]

def classify(covs):
    ds = [x for x in covs if x[0]==0]
    fs = sorted(x for x in covs if x[0]==1 and 0 not in x)
    maxima = {}
    for p in fs:
        d = (0,)*len(p)
        for x in ds:
            if le(x,p): d = comp(d,x)
        maxima[p] = d
    return fs,[p for p in fs if any(maxima[p])],maxima

F,U,D = classify(L)
B = sorted(set(F)-set(U))
Klist = sorted({zeros(d)-g for d in inf},key=lambda k:(len(k),sorted(k)))
T = {K: [cut(d,sorted(I-K)) for d in inf if zeros(d)==K|g] for K in Klist}
print("Feasible, unbounded, bounded:",len(F),len(U),len(B))
weights = (1,2,3,5,7,11,13,17,19,23,29)
def gram(top,idx):
    return det([[prod(weights[i] for i,x,y in zip(idx,p,q) if x!=y)
                 for q in top] for p in top])
def V(rows):
    return gram([p[1:] for p in rows],E[1:])

block_product = Fraction(1)
for K in Klist:
    if K==I: continue
    idx = tuple(sorted(K))
    sub = {cut(x,(0,)+idx) for x in L}
    lk,uk,_ = classify(sub)
    bk = set(lk)-set(uk)
    assert len(bk)==beta(K|g,frozenset())
    actual = {(cut(p,sorted(I-K)),cut(p,(0,)+idx)) for p in U if zeros(D[p])==K|g}
    assert actual=={(d,b) for d in T[K] for b in bk}
    central = gram(T[K],sorted(I-K))
    ratio = Fraction(gram([x[1:] for x in uk],idx),gram([x[1:] for x in lk],idx))
    block_product *= central**len(bk)/ratio**len(T[K])
    if bk: print("nonempty proper stratum:",idx,len(T[K]),len(bk))
vu,vf = V(U),V(F)
assert vu==block_product
print("Direct integer det V_U equals block product:",vu==block_product)

# Check the finite-flat exponent reduction even when (M/0)/J has loops.
allE = I|g
Js = sorted({zeros(s) for s in finite},key=lambda j:(len(j),sorted(j)))
for J in Js:
    topJ = [s for s in finite if zeros(s)==J]
    counts = Counter()
    for s in topJ:
        d = (0,)*len(E)
        for x in inf:
            if le(x,s): d = comp(d,x)
        counts[zeros(d)-g] += 1
    for K in Klist:
        pred = len(T[K])*beta(K|g,J) if J<=K else 0
        assert counts[K]==pred
    assert len(topJ)-sum(counts[K] for K in Klist if K!=I)==beta(allE,J)
    if J==frozenset({1}):
        print("J={1}: contracted finite topes, strata (K,count):",len(topJ),
              [(sorted(K),counts[K]) for K in Klist if counts[K]])
print("Finite-flat exponent reductions verified:",len(Js))

def f(J): return 1-prod(weights[i] for i in J)**2
numer = prod(f(I-K)**(beta(K|g,frozenset())*beta(allE,K|g)) for K in Klist if K!=I)
denom = prod(f(J)**(beta(J,frozenset())*beta(allE,J)) for J in Js if J)
assert Fraction(vu,vf)==Fraction(numer,denom)
print("Multivariate (1) at distinct prime weights: exact agreement")

# Independently verify the full polynomial (2) from the bounded common faces.
data = []
for p in B:
    row = []
    for z in B:
        ds = sum(i!=j for i,j in zip(p,z))
        faces = Counter(2-len(zeros(s)) for s in finite if le(s,p) and le(s,z))
        assert all(ds+2*k<=4 for k in faces)
        row.append((ds,[faces[k] for k in range(3)]))
    data.append(row)
def qint(m,t): return sum(t**k for k in range(m))
# det S is even by conjugation by (-1)^(number of negative coordinates).
# The entry-degree bound 4 gives degree <= 2|B| in t=q^2.
for q in range(2*len(B)+1):
    t = q*q
    S = [[(-q)**d*(c[0]+c[1]*(t-1)+c[2]*(t-1)**2) for d,c in row] for row in data]
    assert det(S)==qint(10,t)**6*qint(8,t)**2
print("From common faces: det S = [10]_t^6 [8]_t^2; exact interpolation nodes:",
      2*len(B)+1)
```
