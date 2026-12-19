```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, groupby, product
from math import factorial
import numpy as np

L = "abcdefxyz"
E = 511
def mask(s):
    return sum(1 << L.index(c) for c in s)
def name(S):
    return "".join(c for i,c in enumerate(L) if S & (1 << i))

J = mask("abcdef")
lines = {mask(s) for s in "abc def aex bdx afy cdy bfz cez".split()}
H = sorted(E ^ S for S in lines)
I = sorted({F&G for F,G in combinations(H,2) if (F&G).bit_count() == 4})
supports = [J^(1<<i) for i in range(6)] + [J] + H + I + [E]
types = [0]*3 + [1]*3 + [2] + [3]*len(H) + [4]*len(I) + [5]
assert len(set(supports)) == len(supports) == len(types)
rank = [S.bit_count()-3+min(3,(E^S).bit_count())-int((E^S) in lines)
        for S in range(E+1)]
assert min(rank[S] for S in supports) == 4

# Independent absolute score: enumerate the admissible LLPP multisets,
# rather than subtracting hyperplane contributions from an unrestricted score.
def admissible(ids):
    if len(ids) <= 3:
        return True
    F = [supports[i] for i in ids]
    if len(F) == 4:
        return rank[F[0]|F[1]|F[2]|F[3]] >= 5
    a,b,c,d,e = F
    return (rank[a|b|c|d|e] == 6 and
            min(rank[a|b|c|d],rank[a|b|c|e],rank[a|b|d|e],
                rank[a|c|d|e],rank[b|c|d|e]) >= 5)

patterns = Counter()
by_degree = Counter()
for k in range(6):
    for ids in combinations_with_replacement(range(len(supports)),k):
        if admissible(ids):
            pattern = tuple(sorted((types[i],sum(1 for _ in g)) for i,g in groupby(ids)))
            patterns[pattern] += 1
            by_degree[k] += 1

P = np.array(list(product(range(6),range(6),range(-2,7),range(-6,3),
                         (1,2),range(4))),dtype=np.int64)
u,v,b,s,w,t = P.T
co = (u,v,b-3*u-3*v,s,w,t)
def choose(x,j):
    y = np.ones_like(x)
    for i in range(j):
        y *= x-i
    return y//factorial(j)
binom = {(i,j):choose(x,j) for i,x in enumerate(co) for j in range(1,6)}
powers = {(i,j):x**j for i,x in enumerate(co) for j in range(1,6)}
Q = np.zeros(len(P),dtype=np.int64)
V = np.zeros_like(Q)
for pattern,count in patterns.items():
    k = sum(j for i,j in pattern)
    term = np.full(len(P),count*(-1)**(5-k),dtype=np.int64)
    for pair in pattern:
        term *= binom[pair]
    Q += term
    if k == 5:
        mult = factorial(5)
        for i,j in pattern:
            mult //= factorial(j)
        term = np.full(len(P),count*mult,dtype=np.int64)
        for pair in pattern:
            term *= powers[pair]
        V += term

A = mask("abcd")
flats = [F for F in range(E+1) if all(rank[F|(1<<i)] > rank[F]
         for i in range(9) if not F&(1<<i))]
assert A in flats and rank[E]-rank[A] == 2
mid = [F for F in flats if A != F != E and F&A == A]
def height(F):
    return sum((co[i] for S,i in zip(supports,types) if S&F == S),
               start=np.zeros(len(P),dtype=np.int64))
print("admissible multiset counts by degree:",sorted(by_degree.items()))
print("intermediate flats and contained supports:")
for F in mid:
    print(name(F), [name(S) for S in supports if F&S == S])
a = height(E)
slack = a+(len(mid)-1)*height(A)-sum(map(height,mid))
assert np.array_equal(slack,a-2*v-w)
hits = np.flatnonzero((V>0)&(Q<0))
print("grid, V>0, Q<0, both:",len(P),int((V>0).sum()),int((Q<0).sum()),len(hits))
print("mass deficit histogram on all hits:",sorted(Counter(map(int,-slack[hits])).items()))
for title,i in [
    ("smallest deficit, then lowest Q",min(hits,key=lambda i:(-slack[i],Q[i],i))),
    ("lowest Q, then smallest deficit",min(hits,key=lambda i:(Q[i],-slack[i],i)))]:
    print(title,":",P[i].tolist(),"V,Q =",int(V[i]),int(Q[i]),
          "mass available, required =",int(a[i]),int((2*v+w)[i]))
signal = (u==5)&(v==5)&(b==0)&(V>0)
i = min(np.flatnonzero(signal),key=lambda i:(Q[i],i))
print("lowest positive-volume signal Q:",P[i].tolist(),int(V[i]),int(Q[i]))
```
