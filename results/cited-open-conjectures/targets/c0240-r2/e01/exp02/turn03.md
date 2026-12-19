```python
from collections import Counter, deque
from itertools import product, combinations_with_replacement
from functools import reduce
from operator import and_, or_
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix

start = monotonic()
lines = [tuple((i-q) % 7 for q in (0,1,3)) for i in range(7)]
anchor = tuple(sorted(lines[0]))
off = tuple(sorted(set(range(7))-set(anchor)))

def positions(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]

def rot(c,j,n):
    j %= n
    return ((c << j) | (c >> (n-j))) & ((1 << n)-1)

def cycles(D):
    # A largest nontrivial branch with deficit <=2 contains two shifts
    # a<b. Their words differ in at most four positions per cycle.
    V = 1 << D
    found = set()
    for gap in range(1,D+1):
        err = [((e >> gap) ^ e) & 1 for e in range(2*V)]
        for root in range(V):
            dist = [99]*V
            dist[root] = 0
            todo = deque([root])
            while todo:
                v = todo.popleft()
                for e in (v,v+V):
                    u = e >> 1
                    if u < root: continue
                    d = dist[v] + err[e]
                    if d < dist[u] and d <= 4:
                        dist[u] = d
                        (todo.append if err[e] else todo.appendleft)(u)

            def visit(u, used, n, word, d):
                for e in (2*u,2*u+1):
                    v = e % V
                    s = d + err[e]
                    if v < root or s + dist[v] > 4: continue
                    w = word | ((e & 1) << n)
                    if v == root:
                        found.add((n+1,w))
                    elif not used & (1 << v):
                        visit(v,used | (1 << v),n+1,w,s)
            visit(root,1 << root,0,0,0)
    return found

def profiles(D):
    # A permutation of the four off-line labels extends to a Fano
    # automorphism. Translate the least shift to zero.
    U = range(D+1)
    profiles = {}
    for q in combinations_with_replacement(U,4):
        for p in product(U,repeat=3):
            if min(q[0],*p): continue
            t = [0]*7
            for j,k in zip(anchor,p): t[j]=k
            for j,k in zip(off,q): t[j]=k
            masks = set(reduce(or_,(1 << t[j] for j in l)) for l in lines)
            minimal = tuple(sorted(m for m in masks
                                   if not any(s!=m and s&m==s for s in masks)))
            if reduce(and_,minimal): continue  # all branches in one translate
            profiles.setdefault(minimal,tuple(t))
    return profiles

def coefficients(key):
    coef = {}
    for m in key:
        delta = Counter({m:1})
        for s,z in coef.items():
            delta[s|m] -= z
        for s,z in delta.items():
            coef[s] = coef.get(s,0)+z
    return {s:z for s,z in coef.items() if z}

def check(D):
    words = cycles(D)
    lengths = Counter(n for n,c in words)
    # Smaller cycles were already covered for arbitrary shifts in turn 2.
    fresh = sorted((n,c) for n,c in words if n>18)
    print("span",D,"simple cycles with some gap mismatch <=4:",len(words),
          "beyond n=18:",len(fresh),"by length:",sorted(lengths.items()),flush=True)
    if not fresh: return True
    prof = profiles(D)
    keys = list(prof)
    data, indices, indptr = [], [], [0]
    for key in keys:
        for s,z in coefficients(key).items():
            data.append(z)
            indices.append(s)
        indptr.append(len(data))
    M = 1 << (D+1)
    mat = csr_matrix((np.array(data,dtype=np.int64),indices,indptr),
                     shape=(len(keys),M))
    print("non-common-label branch profiles",len(keys),
          "nonzero IE coefficients",mat.nnz, flush=True)
    shifts = [(s & -s).bit_length()-1 for s in range(M)]
    best = Fraction(0)
    example = None
    ties = 0
    for i in range(0,len(fresh),128):
        if monotonic()-start > 247:
            print("PARTIAL span",D,"tested",i,"of",len(fresh),flush=True)
            return False
        batch = fresh[i:i+128]
        values = np.empty((len(batch),M),dtype=np.int64)
        targets = []
        for b,(n,c) in enumerate(batch):
            A = [rot(c,k,n) for k in range(D+1)]
            meets = [(1 << n)-1]*M
            assert c.bit_count()+7 < 63
            v = [0]*M
            for s in range(1,M):
                m = meets[s&(s-1)] & A[shifts[s]]
                meets[s] = m
                v[s] = 1 << m.bit_count()
            values[b] = v
            targets.append(1 << c.bit_count())
        N = mat @ np.ascontiguousarray(values.T)
        for b,(n,c) in enumerate(batch):
            h = int(np.argmax(N[:,b]))
            z = int(N[h,b])
            target = targets[b]
            ties += int(np.count_nonzero(N[:,b]==target))
            if z*best.denominator > target*best.numerator:
                best = Fraction(z,target)
                example = (n,positions(c),prof[keys[h]],z,target)
            if z > target:
                t = prof[keys[h]]
                A = [rot(c,k,n) for k in t]
                H = [reduce(and_,(A[j] for j in l)) for l in lines]
                assert all(any((u|v)&~a==0 for a in A) for u in H for v in H)
                exact = sum((-1)**(s.bit_count()+1) *
                            (1 << reduce(and_,(H[j] for j in positions(s))).bit_count())
                            for s in range(1,128))
                assert z == exact
                print("COUNTEREXAMPLE",dict(n=n,C=positions(c),
                      B=positions(((1<<n)-1)^c),t=t,H=list(map(positions,H)),
                      N=z,target=target),flush=True)
                return False
    print("COMPLETE span",D,"n>18 cycle/profile evaluations",len(fresh)*len(keys),
          "ties",ties,"best",str(best),"example",example,
          "seconds",round(monotonic()-start,1),flush=True)
    return True

# For any fixed tuple in [0,D], a closed word walk splits into simple
# cycles, partitioning its positions. Every global allowed hole set
# restricts on each part to an allowed hole set of that cycle, since the
# D+1 edge window is unchanged. The targets multiply exactly.
for D in (6,7,8,9):
    if monotonic()-start > 190 or not check(D): break
```
