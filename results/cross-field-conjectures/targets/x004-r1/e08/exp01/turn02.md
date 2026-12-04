```python
from itertools import permutations
from collections import Counter
from math import gcd

I = tuple(range(5))

def swap(p, k):
    return p[:k] + (p[k+1], p[k]) + p[k+2:]

def move(s, e):
    h, k = e
    a, b = s
    return (swap(a, k), b) if h == 1 else (a, swap(b, k))

def rr(s):
    left = set(I)
    mask = 0
    for t in I:
        g = next(g for g in s[t % 2] if g in left)
        left.remove(g)
        if t % 2 == 0:
            mask |= 1 << g
    return mask

def diff(new, old, h):
    return tuple((1 if h == 1 else -1) *
                 (((new >> x) & 1) - ((old >> x) & 1)) for x in I)

cuts = [(h, k) for h in (1, 2) for k in range(4)]
P = list(permutations(I))
idx = {p:i for i,p in enumerate(P)}
G = [[] for _ in range(5*len(P))]
for p in P:
    s = I, p
    old = rr(s)
    for e in cuts:
        a, b = move(s, e)
        new = rr((a, b))
        if new == old:
            continue
        j = idx[tuple(a.index(g) for g in b)]
        for x in I:
            G[5*idx[p]+x].append((5*j+a.index(x), e,
                                   diff(new, old, e[0])[x] if e[0] == 1 else 0))

# Exact Fourier-Motzkin feasibility for homogeneous comparisons. Set the
# last utility to zero by translation; scale all strict margins to >= 1.
def feasible(rows):
    D = {}
    def add(T, a, b):
        d = gcd(*a, b) or 1
        a, b = tuple(v//d for v in a), b//d
        if not any(a):
            return b <= 0
        T[a] = max(b, T.get(a,b))
        return True
    for a,b in rows:
        if not add(D, a[:-1], b):
            return False
    while D:
        k = min(range(len(next(iter(D)))),
                key=lambda k: sum(a[k]>0 for a in D)*sum(a[k]<0 for a in D))
        pos, neg, T = [], [], {}
        for a,b in D.items():
            c, z = a[k], a[:k]+a[k+1:]
            if c:
                (pos if c>0 else neg).append((c,z,b))
            elif not add(T,z,b):
                return False
        for c,z,b in pos:
            for d,y,f in neg:
                if not add(T,tuple(c*j-d*i for i,j in zip(z,y)),c*f-d*b):
                    return False
        D = T
    return True

def lift(p, word, show=False):
    s0 = s = I, p
    strict = {1:[], 2:[]}
    weak = {1:[], 2:[]}
    circulation = [0]*5
    laps = 0
    while True:
        laps += 1
        for h,k in word:
            old = rr(s)
            choices = [old] + [rr(move(s,(h,j))) for j in range(4)]
            s = move(s,(h,k))
            new = rr(s)
            assert new == choices[k+1] and new != old
            d = diff(new,old,h)
            strict[h].append((d,1))
            weak[h].extend((diff(new,v,h),0) for v in choices)
            if h == 1:
                circulation = [i+j for i,j in zip(circulation,d)]
            if show:
                print("agent,cut,A1_masks[stay,cut1,cut2,cut3,cut4],chosen:",
                      h,k+1,choices,new)
        if s == s0:
            break
        assert laps < 120
    S = all(feasible(strict[h]) for h in (1,2))
    B = all(feasible(strict[h]+weak[h]) for h in (1,2))
    return laps, tuple(circulation), S, B

witness = [(2,2),(1,0),(2,0),(2,2),(2,0),(1,0)]
print("named witness (masks always describe agent 1):")
print("laps,circulation,strict_feasible,best_feasible:",
      lift((0,3,2,4,1),witness,True))

# Independently enumerate every simple quotient cycle of length <= 6.
# Its minimum vertex fixes rotation; compare the cut word with its reverse
# to fix orientation. A shortest walk of nonzero weight must be simple.
counts, status = Counter(), Counter()
def dfs(root, u, seen, word, weight):
    for v,e,w in G[u]:
        path = word+(e,)
        if v == root:
            if path < path[::-1]:
                nz = bool(weight+w)
                counts[len(path),nz] += 1
                if nz:
                    for oriented in (path,path[::-1]):
                        laps, circ, S, B = lift(P[root//5],oriented)
                        assert circ[root % 5]
                        status[len(path),laps,S,B] += 1
        elif len(path)<6 and v>root and v not in seen:
            dfs(root,v,seen|{v},path,weight+w)

for u in range(len(G)):
    dfs(u,u,{u},(),0)
print("simple quotient cycles (length,nonzero):",sorted(counts.items()))
print("oriented nonzero witnesses (length,laps,strict_feasible,best_feasible):",
      sorted(status.items()))
```
