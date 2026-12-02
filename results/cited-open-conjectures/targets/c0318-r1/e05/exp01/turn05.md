```python
from functools import cache
from itertools import combinations
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

chords = [e for e in combinations(range(10),2) if 1<e[1]-e[0]<9]
bit = {e:1<<i for i,e in enumerate(chords)}
def edge(a,b):
    return bit.get(tuple(sorted((a,b))),0)

@cache
def tri(a,b):
    if b-a<=1:
        return (0,)
    return tuple(x|y|edge(a,k)|edge(k,b) for k in range(a+1,b)
                 for x in tri(a,k) for y in tri(k,b))
T = sorted(tri(0,9))
F = [sum(edge(i,j) for j in range(10)) for i in range(10)]
N = sorted(set(T)-set(F))
assert len(T)==len(set(T))==1430 and len(N)==1420
ear = [edge((i-1)%10,(i+1)%10) for i in range(10)]
@cache
def orbit(t):
    es = [e for e in chords if bit[e]&t]
    return frozenset(sum(edge((s*i+b)%10,(s*j+b)%10) for i,j in es)
                     for s in (-1,1) for b in range(10))
orbs = sorted({orbit(t) for t in N},key=min)

# Try to replace the large one-fan and presence LP certificates by integral
# partitions. Use two ear stars, each of size 427, as lists of anchor bins.
def match(L,R,ok):
    A = csr_matrix([[ok(a,b) for b in R] for a in L],dtype=np.int8)
    jj = maximum_bipartite_matching(A,perm_type="column")
    return [(i,int(j)) for i,j in enumerate(jj) if j>=0]

def partition(S,a,b,seed,allowance):
    both = [t for t in S if a&t and b&t]
    L = [t for t in S if a&t and not b&t]
    R = [t for t in S if b&t and not a&t]
    outsiders = [t for t in S if not (a|b)&t]
    if seed:
        rng = np.random.default_rng(seed)
        rng.shuffle(R)
        rng.shuffle(L)
    p = match(L,R,lambda t,u:not t&u)
    bins = [[t] for t in both] + [[L[i],R[j]] for i,j in p]
    used = {u for C in bins for u in C}
    bins += [[u] for u in L+R if u not in used]
    unions = [sum(C) for C in bins]
    q = match(outsiders,unions,lambda t,mask:not t&mask)
    used = set()
    for i,j in q:
        bins[j].append(outsiders[i])
        used.add(i)
    for i,t in enumerate(outsiders):
        if i not in used:
            j = next((j for j,C in enumerate(bins) if all(not t&u for u in C)),None)
            if j is None:
                bins.append([t])
            else:
                bins[j].append(t)
    flat = [t for C in bins for t in C]
    assert sorted(flat)==sorted(S) and all(not x&y for C in bins for x,y in combinations(C,2))
    return len(bins),sorted(Counter(map(len,bins)).items()),len(p),len(q)

def anchored(t,allowance,tries=12):
    S = [u for u in N if u&t]
    es = [e for e in ear if t&e]
    best = None
    for a,b in combinations(es,2):
        for seed in range(tries):
            info = partition(S,a,b,seed,allowance)
            if best is None or info[0]<best[0]:
                best = (info[0],hex(a),hex(b),seed,info[1:])
            if best[0]<=allowance:
                return best
    return best

for label,t,allowance in [('one fan',F[0],428),('zero fans, near-fan present',0xfe,429)]:
    result = anchored(t,allowance)
    print(label,"anchor",hex(t),"integral partition:",result,flush=True)

# Seek a short absence certificate: separate orbits need no joint master
# if the sum of their individual intersecting-family bounds is small enough.
def maxclique(S,disjoint):
    A = [sum(1<<j for j,u in enumerate(S) if j!=i and bool(t&u)!=disjoint)
         for i,t in enumerate(S)]
    @cache
    def f(q):
        if not q: return 0
        b=q&-q
        return max(f(q^b),1+f(q&A[b.bit_length()-1]))
    return f((1<<len(S))-1)

stats = [(min(O),len(O),maxclique(sorted(O),False),maxclique(sorted(O),True)) for O in orbs]
print("Single-orbit exact maximum sum:",sum(v for _,_,v,_ in stats),
      "versus fractional single-orbit sum:",sum(Fraction(s,a) for _,s,_,a in stats))
print("Single-orbit bound histogram (size, intersecting max, disjoint max):",
      sorted(Counter((s,v,a) for _,s,v,a in stats).items()))
print("Largest contributions by orbit:",[(hex(t),s,v,a) for t,s,v,a in
      sorted(stats,key=lambda row:(-row[2],row[0]))[:16]])
```
