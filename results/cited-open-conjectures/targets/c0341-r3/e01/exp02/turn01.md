```python
from itertools import combinations, product
from fractions import Fraction
from collections import Counter
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# L[(d-1)*6+i%6] is the length replacing edge (i,i+d), d=1,2,3.
seed = (3,1,1,1,3,2, 2,2,2,2,2,2, 3,1,3,3,1,3)
def edge(i,j):
    i,j = sorted((i,j))
    return 6*(j-i-1) + i%6

# Every cycle of subdivided length <=7 projects to a simple base cycle
# with <=7 edges. Translate its least vertex into [0,5].
cycles = set()
def walk(path):
    s,v = path[0],path[-1]
    if len(path)>=3 and v-s<=3 and path[1]<v:
        cycles.add(tuple(sorted(edge(i,j) for i,j in zip(path,path[1:]+[s]))))
    if len(path)==7:
        return
    for u in range(max(s+1,v-3), v+4):
        if u not in path and u-s<=3*(8-len(path)-1):
            walk(path+[u])
for s in range(6):
    walk([s])
C = np.array([np.bincount(c,minlength=18) for c in sorted(cycles)],dtype=np.int16)
def short_odd(L):
    weights = C @ np.asarray(L,dtype=np.int16)
    return int(np.min(weights[(weights%2==1) & (weights<=7)],initial=9))

bits = np.array([[(mask>>i)&1 for mask in range(16)] for i in range(4)])
def row(j,values):
    r = np.zeros(96,dtype=int)
    r[16*j:16*j+16] = values
    return r
E,h = [],[]
for j in range(6):
    E.append(row(j,1)); h.append(5)
    for i in range(4):
        E.append(row(j,bits[i])); h.append(2)
    for t in range(8):
        E.append(row(j,(np.arange(16)>>1)==t) -
                 row((j+1)%6,(np.arange(16)&7)==t))
        h.append(0)
E,h = np.array(E),np.array(h)
Es = csr_matrix(E)
pairs = [(j,edge(j+i,j+q),row(j,bits[i]*bits[q]))
         for j in range(6) for i,q in combinations(range(4),2)]

def diagonal(L):
    U,v = [],[]
    for _,e,r in pairs:
        n = L[e]
        # Odd 2t+1: overlap <= t; even 2t: overlap >= 2-t.
        if n<4:
            U.append(r if n%2 else -r)
            v.append(n//2 if n%2 else n//2-2)
    U = np.array(U,dtype=int).reshape(-1,96)
    v = np.array(v,dtype=int)
    out = linprog(np.zeros(96),A_eq=Es,b_eq=h,A_ub=csr_matrix(U),b_ub=v,
                  bounds=(0,None),method="highs-ds")
    if not out.success:
        return out.message,None
    x = [Fraction(float(t)).limit_denominator(10**6) for t in out.x]
    D = lcm(*(t.denominator for t in x))
    X = np.array([int(t*D) for t in x],dtype=object)
    assert min(X)>=0 and np.all(E@X==h.astype(object)*D)
    assert np.all(U@X<=v.astype(object)*D)
    return D,X.reshape(6,16)

# Fix the separating square on terminals 1,2,3: its three paths have
# lengths 1,1,2. Vary up to two other entries independently in {1,2,3,4}.
free = sorted(set(range(18))-{edge(1,2),edge(2,3),edge(1,3)})
counts,denoms,flags = Counter(),Counter(),[]
for distance in range(3):
    for changed in combinations(free,distance):
        for vals in product(*[[n for n in range(1,5) if n!=seed[e]] for e in changed]):
            L = list(seed)
            for e,n in zip(changed,vals):
                L[e]=n
            g = short_odd(L)
            if g<7:
                counts[distance,"ineligible",g]+=1
                continue
            D,X = diagonal(L)
            if X is None:
                flags.append((L,D))
                counts[distance,"flag",g]+=1
                continue
            counts[distance,"exact diagonal",g]+=1
            denoms[D]+=1
            if distance==0:
                print("seed odd girth (9 means >=9):",g,"denominator:",D)
                print("seed bag certificates as (mask, numerator):",
                      [[(m,int(n)) for m,n in enumerate(bag) if n] for bag in X])
                print("seed initial trace numerators:",
                      [int(sum(X[0,m] for m in range(16) if m%8==t)) for t in range(8)])
print("counts (distance, result, odd girth truncated at 9):",sorted(counts.items()))
print("certificate denominators:",sorted(denoms.items()))
print("flags requiring an infeasibility/drift certificate:",len(flags),flags[:10])
```
