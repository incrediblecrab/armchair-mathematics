```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd, lcm
from time import monotonic
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

start = monotonic()
N, n = 12, 9
T = ((0,2),(2,4),(0,4),(0,5),(5,7),(7,9),(5,9),(0,9),(0,10))
boundary = tuple((i,i+1) for i in range(N-1)) + ((0,N-1),)
edges = T + boundary
arcs = [t for t in combinations(range(N),2) if t not in boundary]
p = len(edges)
E = [tuple(int(i==j) for j in range(p)) for i in range(p)]

def arc(a,b): return min(a,b),max(a,b)
def cross(u,v):
    a,b=u; c,d=v
    return a<c<b<d or c<a<d<b
def mul(A,B):
    C=Counter()
    for u,c in A.items():
        for v,d in B.items():
            C[tuple(x+y for x,y in zip(u,v))] += c*d
    return C
@cache
def P(t):
    if t in edges: return Counter({E[edges.index(t)]:1})
    a,b=t
    k=next(i for i,s in enumerate(T) if cross(t,s)); c,d=T[k]
    R=mul(P(arc(a,c)),P(arc(b,d))) + mul(P(arc(a,d)),P(arc(b,c)))
    return Counter({tuple(x-y for x,y in zip(u,E[k])):h for u,h in R.items()})

# Keeping boundary exponents distinguishes summands that may coincide after
# specialization. Projection onto the first n rows sets boundary variables to 1.
B=Matrix.zeros(p,n)
for a,b,c in combinations(range(N),3):
    sides=[(a,b),(b,c),(a,c)]
    if not set(sides)<=set(edges): continue
    for s,t in zip(sides,sides[1:]+sides[:1]):
        if t in T: B[edges.index(s),T.index(t)] += 1
        if s in T: B[edges.index(t),T.index(s)] -= 1
rows=list(B.T.rref()[1])
assert len(rows)==n
inv=B[rows,:].inv()
Bm=B[:n,:]
S=[list(P(t)) for t in arcs]
H=[]
for s in S:
    hs=[]
    for u in s:
        delta=Matrix([x-y for x,y in zip(u,s[0])])
        h=inv*delta[rows,:]
        assert B*h==delta and all(v.is_Integer for v in h)
        hs.append(tuple(map(int,h)))
    lo=tuple(map(min,zip(*hs)))
    bits=[]
    for h in hs:
        x=tuple(a-b for a,b in zip(h,lo))
        assert set(x)<={0,1}
        bits.append(sum(v<<i for i,v in enumerate(x)))
    H.append(bits)

# For the split of boundary gaps a,b, the tree distance is 1 on arcs
# separating the two sides. A collection with strictly positive lengths
# admits a boundary-zero normalization exactly when its alternating boundary
# imbalance vanishes for some such lengths (zero signs only, or both signs).
width=max(map(len,S)); mask=(1<<width)-1
full=sum(((1<<len(s))-1)<<(k*width) for k,s in enumerate(S))
def rayface(t):
    a,b=t
    w=[int((a<i<=b)!=(a<j<=b)) for i,j in edges]
    assert sum((-1)**i*x for i,x in enumerate(w[n:]))==(-1)**a+(-1)**b
    F=0
    for k,s in enumerate(S):
        scores=[sum(x*y for x,y in zip(w,u)) for u in s]
        m=max(scores)
        F |= sum(1<<i for i,x in enumerate(scores) if x==m)<<(k*width)
    return F
RF=list(map(rayface,arcs))
sign=[(1 if a%2==0 else 2) if a%2==b%2 else 0 for a,b in arcs]
compat=[sum(1<<j for j in range(i+1,len(arcs)) if not cross(t,arcs[j]))
        for i,t in enumerate(arcs)]

@cache
def blocks(k,f):
    hs=[h for i,h in enumerate(H[k]) if f>>i&1]
    assert hs
    D={}
    for j in range(n):
        col=tuple(v>>j&1 for v in hs)
        if min(col)!=max(col):
            D[col]=D.get(col,0) | 1<<j
    V=set(hs)
    for b in D.values():
        assert any(not(v&b) and (v|b) in V for v in V)
    return sum(1<<b for b in D.values())

# If the projected columns have a single primitive relation with all
# nonzero coefficients ±1, a saturated total lattice implies saturation
# for every subset: dropping any circuit member leaves an integral basis.
@cache
def classify(key):
    bs=[i for i in range(1,key.bit_length()) if key>>i&1]
    if not bs: return "independent saturated",(),()
    hs=Matrix(n,len(bs),lambda i,j:(bs[j]>>i)&1)
    A=Bm*hs
    D=smith_normal_form(A,domain=ZZ)
    invs=tuple(abs(int(D[i,i])) for i in range(min(D.shape)) if D[i,i])
    if any(v!=1 for v in invs): return "torsion",invs,()
    if len(invs)==len(bs): return "independent saturated",invs,()
    if len(invs)!=len(bs)-1: return "multiple relations",invs,()
    v=A.nullspace()[0]; den=lcm(*(int(x.q) for x in v))
    rel=[int(den*x) for x in v]; g=gcd(*rel)
    rel=tuple(x//g for x in rel)
    return ("unit circuit saturated" if max(map(abs,rel))==1 else
            "nonunit circuit"),invs,rel

census=Counter(); stats=Counter(); first={}; circuit_sizes=Counter()
def visit(cand,f,sg,chosen):
    census[(len(chosen),sg in (0,3))] += 1
    if sg in (0,3):
        key=0; rem=f
        for k in range(len(arcs)):
            key |= blocks(k,rem&mask); rem >>= width
        kind,invs,rel=classify(key)
        stats[kind]+=1
        if kind=="unit circuit saturated": circuit_sizes[sum(x!=0 for x in rel)]+=1
        if kind not in first:
            first[kind]=(tuple(arcs[j] for j in chosen),invs,rel,
                         [b for b in range(1,key.bit_length()) if key>>b&1])
    while cand:
        h=cand&-cand; cand^=h; j=h.bit_length()-1
        visit(cand&compat[j],f&RF[j],sg|sign[j],chosen+(j,))

grading=tuple(((-1)**a+(-1)**b)//2 for a,b in T)
assert Bm*Matrix(grading)==Matrix.zeros(n,1) and Bm.rank()==n-1
print("seed",T,"grading",grading,"extended support sizes",
      sorted(Counter(map(len,S)).items()),flush=True)
visit((1<<len(arcs))-1,full,0,())
print("feasible split sets by size:",[census[k,True] for k in range(n+1)])
print("all split sets:",sum(census.values()),"feasible:",sum(stats.values()))
print("all-factor projected column unions:",dict(stats))
print("unit-circuit support lengths:",sorted(circuit_sizes.items()))
for kind,ex in first.items():
    if kind not in ("independent saturated","unit circuit saturated"):
        print("investigate",kind,ex)
print("distinct union matrices",classify.cache_info().currsize,
      "single-factor faces",blocks.cache_info().currsize,
      "seconds",round(monotonic()-start,2))
```
