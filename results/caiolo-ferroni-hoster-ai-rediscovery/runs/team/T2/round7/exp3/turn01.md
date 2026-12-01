```python
from itertools import product
from math import comb
from fractions import Fraction as Q
from functools import lru_cache
import numpy as np
import sympy as sp

a = (2, 3, 3, 4, 3)
R = 11
def branch(b, c, cap):
    return [s for s in product(range(b+1), range(c+1)) if sum(s) < cap] + [(b,c)]
A, B = branch(2,3,4), branch(3,4,5)
states = list(product(range(len(A)), range(len(B)), range(4)))
def rank(s):
    i,j,k = s
    if s == (len(A)-1,len(B)-1,3):
        return 11
    return min(sum(A[i]),4) + min(sum(B[j]),5) + k
root = states[-1]
groups = [[i for i,s in enumerate(states) if rank(s)==l and (l<11 or s==root)]
          for l in range(12)]
order = sum(groups, [])
bounds = np.cumsum([0]+list(map(len,groups)))
sl = [slice(bounds[l],bounds[l+1]) for l in range(12)]
print("flat type counts by rank:", list(map(len,groups)), flush=True)

def leaf_entry(u,v,b,n):
    if v>u: return 0
    if v==b: return 1
    return comb(n if u==b else u,v)
@lru_cache(None)
def branch_matrix(b,c,cap,n,m):
    types = branch(b,c,cap)
    return np.array([[leaf_entry(u,i,b,n)*leaf_entry(v,j,c,m)
                      for i,j in types] for u,v in types],dtype=object)
def incidence(n):
    Z1 = branch_matrix(2,3,4,*n[:2])
    Z2 = branch_matrix(3,4,5,*n[2:4])
    Z3 = np.array([[leaf_entry(i,j,3,n[4]) for j in range(4)] for i in range(4)],dtype=object)
    return np.kron(np.kron(Z1,Z2),Z3)[np.ix_(order,order)]

def chow(g):
    return [sum(int(g[h])*comb(10-2*h,k-h) for h in range(6) if h<=k<=10-h)
            for k in range(11)]
def gamma(Z):
    F = [np.ones((1,1),dtype=object)]
    for l in range(1,12):
        row = np.zeros((len(groups[l]),l+1),dtype=object)
        if l==11:
            extra = np.zeros_like(row)
        for j in range(l):
            d = l-j
            lower = Z[sl[l],sl[j]] @ F[j]
            term = lower if d%2 else -lower
            for k in range(d+1):
                row[:,k:k+j+1] += term
            if l==11:
                extra[:,d:d+j+1] -= term
        F.append(row)
    H = (row+extra)[0].tolist()
    assert H[-1]==0 and H[:-1]==H[-2::-1]
    g = []
    for i in range(6):
        g.append(H[i]-sum(v*comb(10-2*j,i-j) for j,v in enumerate(g)))
    assert chow(g)==H[:-1]
    return g

def flag_gamma(Z):
    # At rank l, column J counts chains with intermediate rank set J
    # ending at a fixed flat of the indicated type.
    chain = [None]
    for l in range(1,12):
        v = np.ones((len(groups[l]),1<<(l-1)),dtype=object)
        for j in range(1,l):
            v[:,1<<(j-1):1<<j] = Z[sl[l],sl[j]] @ chain[j]
        chain.append(v)
    beta = chain[11][0].tolist()
    for j in range(10):
        for s in range(1024):
            if s & (1<<j): beta[s] -= beta[s^(1<<j)]
    return [sum(beta[1023^s] for s in range(512) if not (s & (s<<1)) and s.bit_count()==k)
            for k in range(6)]

grid = np.empty(a+(6,),dtype=object)
for d in np.ndindex(a):
    n = tuple(x+y for x,y in zip(a,d))
    Z = incidence(n)
    g = gamma(Z)
    grid[d] = g
    if d in [(0,)*5, tuple(i-1 for i in a)]:
        assert flag_gamma(Z)==g
C = grid.copy()
for i,b in enumerate(a):
    C = np.stack([np.diff(C,n=k,axis=i).take(0,axis=i) for k in range(b)],axis=i)
rows = [(d,tuple(map(int,C[d]))) for d in np.ndindex(a) if any(C[d])]
zero = [d for d in np.ndindex(a) if not any(C[d])]
print("base gamma:",grid[(0,)*5].tolist(),"base H:",chow(grid[(0,)*5]))
print("across-branch mixed difference d=(1,0,1,0,0):",C[1,0,1,0,0].tolist())
print("nonzero / zero rows:",len(rows),len(zero),"zero indices:",zero)
print("distinct nonzero coefficient polynomials:",len(set(p for d,p in rows)),flush=True)

t = sp.symbols("t")
def poly(p):
    return sp.Poly.from_list(list(reversed(p)),gens=t,domain=sp.ZZ)
def rational(v):
    num, den = v.as_numer_denom()
    return Q(int(num),int(den))
def scaled(p,x):
    return sum(c*x.numerator**j*x.denominator**(5-j) for j,c in enumerate(p))
isol = {}
for d,p in rows:
    if p not in isol:
        isol[p] = [(rational(u),rational(v),int(m)) for (u,v),m in
                   poly(p).intervals(eps=sp.Rational(1,10**8))]
allfive = all(len(I)==5 and all(v<0 and m==1 for u,v,m in I) for I in isol.values())
print("every nonzero row has five simple strictly negative roots:",allfive)

def simple_between(lo,hi):
    powers = [-Q(2)**k for k in range(-48,49) if lo < -Q(2)**k < hi]
    if powers: return min(powers,key=lambda x: abs(2*x-lo-hi))
    for den in range(1,4097):
        num = (lo*den).__floor__()+1
        if Q(num,den)<hi: return Q(num,den)
    return (lo+hi)/2

cuts = []
if allfive:
    for j in range(4):
        lo,hi = max(I[j][1] for I in isol.values()), min(I[j+1][0] for I in isol.values())
        if lo<hi: cuts.append(simple_between(lo,hi))
if len(cuts)!=4:
    cuts = []
    base_intervals = isol[tuple(grid[(0,)*5])]
    if len(base_intervals)==5:
        edges = {x for I in isol.values() for u,v,m in I for x in (u,v)}
        for j in range(4):
            lo,hi = base_intervals[j][1],base_intervals[j+1][0]
            divs = sorted({lo,hi}|{x for x in edges if lo<x<hi})
            for x in [simple_between(u,v) for u,v in zip(divs,divs[1:])] + divs[1:-1]:
                if all((-1)**j*scaled(p,x)>=0 for p in isol) and (-1)**j*scaled(grid[(0,)*5],x)>0:
                    cuts.append(x)
                    break
if len(cuts)==4:
    def certificate(p):
        return [p[5]]+[(-1)**j*scaled(p,x) for j,x in enumerate(cuts)]+[p[0]]
    minima = list(map(min,zip(*(certificate(p) for d,p in rows))))
    base_signs = certificate(grid[(0,)*5])
    print("cuts left to right:",list(map(str,cuts)))
    print("minima among nonzero rows [leading, four signed cleared cuts, constant]:",minima)
    print("base row signed values:",base_signs)
    passed = min(minima)>=0 and min(base_signs)>0
else:
    passed = False
print("unbounded family certificate:",passed,flush=True)

if not passed:
    offsets = (0,1,4,16,64)
    values = C
    for i,b in enumerate(a):
        W = np.array([[comb(s,j) if j<=s else 0 for j in range(b)] for s in offsets],dtype=object)
        values = np.moveaxis(np.tensordot(W,values,axes=(1,i)),0,i)
    histogram = {}
    for idx in np.ndindex((5,)*5):
        p = values[idx].tolist()
        q = poly(p).sqf_part()
        neg = int(q.count_roots(-sp.oo,0))
        key = (q.degree(),neg)
        histogram[key] = histogram.get(key,0)+1
        if neg!=q.degree():
            n = tuple(b+offsets[i] for b,i in zip(a,idx))
            Z = incidence(n)
            assert gamma(Z)==flag_gamma(Z)==p
            print("deficit n,g,H,squarefree degree,negative roots:",n,p,chow(p),key)
            print("Sturm sequence:",q.sturm())
            break
    print("Sturm histogram:",histogram)
```
