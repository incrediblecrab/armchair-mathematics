```python
from functools import cache
from itertools import product
from math import comb, prod
import numpy as np

# Bit order on each oriented branch is i,j,u,v.
masks = (5, 6, 9, 10, 7, 11, 13, 14)
cost = {m: 4-m.bit_count() for m in masks}
def swap(m, a, b):
    return m ^ ((1<<a) | (1<<b)) if ((m>>a) ^ (m>>b)) & 1 else m

@cache
def local(p):
    p = tuple(sorted(p))
    return min(p, tuple(sorted(swap(m,2,3) for m in p)))
@cache
def flip(p):
    return local(tuple(swap(m,0,1) for m in p))
def canonical(g):
    r = tuple(flip(p) for p in reversed(g))
    return min(v[j:]+v[:j] for v in (g,r) for j in range(4))

B = 6
profiles = [set() for _ in range(B+1)]
def gen(p, start, w):
    profiles[w].add(local(p))
    for j in range(start,len(masks)):
        m = masks[j]
        if w+cost[m] <= B:
            gen(p+(m,),j,w+cost[m])
gen((),0,0)

@cache
def root(k):
    xs = np.array([(a,b,c,e) for a in range(k+1)
                   for b in range(k-a+1) for c in range(k-a-b+1)
                   for e in range(k-a-b-c+1)], dtype=np.intp)
    return tuple(xs[:,j]*(k+1)+xs[:,(j+1)%4] for j in range(4))

@cache
def branch(k,p):
    arr = [0]*((k+1)**2)
    for a in range(k+1):
        for b in range(k-a+1):
            z = 0
            for u in range(k-a-b+1):
                for v in range(k-a-b-u+1):
                    x = (a,b,u,v)
                    z += prod(comb(k-sum(x[j] for j in range(4) if (m>>j)&1)
                                   +cost[m],cost[m]) for m in p)
            arr[a*(k+1)+b] = z
    return np.array(arr, dtype=np.int64 if max(arr)<2**63 else object)

def counts(g, upto):
    out = []
    for k in range(upto+1):
        # Drop separator constraints: an upper bound on the entire nonnegative sum.
        bound = (comb(k+4,4)*comb(k+2,2)**4 *
                 prod(comb(k+cost[m],cost[m]) for p in g for m in p))
        indices = root(k)
        terms = branch(k,g[0])[indices[0]].astype(
            np.int64 if bound < 2**63 else object, copy=False)
        for j in (1,2,3):
            terms *= branch(k,g[j])[indices[j]]
        out.append(int(terms.sum()))
    return tuple(out)

def recover(s,L):
    h = tuple(sum((-1)**j*comb(s+5,j)*L[i-j] for j in range(i+1))
              for i in range(len(L)))
    ga = []
    for i in range(min(s//2+1,len(h))):
        ga.append(h[i]-sum(comb(s-2*a,i-a)*v for a,v in enumerate(ga)))
    return h,tuple(ga)

for w in range(B+1):
    cases = set()
    for a in range(w+1):
        for b in range(w-a+1):
            for c in range(w-a-b+1):
                e = w-a-b-c
                cases.update(canonical(g) for g in product(
                    profiles[a],profiles[b],profiles[c],profiles[e]))
    distinct, hits, zeros = set(), [], 0
    mins = None
    s = 8+w
    for g in sorted(cases):
        L = counts(g,s//2)
        h,ga = recover(s,L)
        distinct.add(ga)
        mins = list(ga) if mins is None else list(map(min,mins,ga))
        zeros += int(0 in ga)
        if min(ga)<0:
            hits.append((g,L,h,ga))
    print("extra_vertices,profiles,distinct_gamma,zero_profiles,negative_profiles,min_by_index:",
          w,len(cases),len(distinct),zeros,len(hits),mins,flush=True)
    if hits:
        print("FIRST NEGATIVE",hits[0],flush=True)
        break

g = ((5,10,7),(13,14),(6,11),(9,))
s = 8+sum(cost[m] for p in g for m in p)
L = counts(g,s)
h,ga = recover(s,L)
assert h == h[::-1]
assert all(sum(v*comb(s-2*a,i-a) for a,v in enumerate(ga)
               if 0 <= i-a <= s-2*a)==h[i] for i in range(s+1))
print("asymmetric four-branch witness: masks,s,L_through_middle,h,gamma",
      g,s,L[:s//2+1],h,ga,flush=True)
```
