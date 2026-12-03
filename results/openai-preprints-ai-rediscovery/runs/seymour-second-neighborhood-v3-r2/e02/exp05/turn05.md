```python
from itertools import combinations, permutations
from collections import Counter
import hashlib
import numpy as np

# Canonical ternary encodings, in the same convention as turn 1.
edges = list(combinations(range(6), 2))
idx = {e:i for i,e in enumerate(edges)}
P = list(permutations(range(6)))
tab = np.zeros((3,243,720), dtype=np.int32)
for g in range(3):
    for j in range(5):
        a,b = edges[5*g+j]
        for c,p in enumerate(P):
            w = 3**idx[tuple(sorted((p[a],p[b])))]
            for h in (1,2):
                u = h if p[a] < p[b] else 3-h
                tab[g,h*3**j:(h+1)*3**j,c] = tab[g,:3**j,c] + u*w

bits = [[i for i in range(6) if x>>i&1] for x in range(64)]
subs = [[y for y in range(64) if y&x==y] for x in range(64)]
bc = int.bit_count
stages = ["initial","single tight test","common E","B capacity","child rows","rank capacity"]
counts, strata = Counter(), Counter()
ids = {s:[] for s in stages}
seen = np.zeros(3**15,dtype=np.bool_)

for code in range(len(seen)):
    if seen[code]: continue
    orbit = tab[0,code%243]+tab[1,code//243%243]+tab[2,code//59049]
    assert int(orbit.min())==code
    seen[orbit] = True
    orbit_size = 720//int(np.count_nonzero(orbit==code))
    D = [0]*6
    for j,(a,b) in enumerate(edges):
        h = code//3**j%3
        if h==1: D[a] |= 1<<b
        if h==2: D[b] |= 1<<a
    d = list(map(bc,D))
    if min(d)<1: continue
    L = sum(1<<i for i in range(6) if d[i]==1)
    U = [0]*64
    for x in range(1,64):
        U[x] = U[x&(x-1)] | D[(x&-x).bit_length()-1]
    T = [U[D[i]] & ~(D[i]|1<<i) for i in range(6)]
    def passed(s):
        ids[s].append(code)
        counts[s] += orbit_size
        strata[s,bc(L)] += 1
    passed(stages[0])
    if any(bc(T[i]&L)>=1+bc(D[i]&~L) for i in bits[L]): continue
    passed(stages[1])
    best = 1
    # R=E ∩ A. No masks indexed by the vertices of B, nor any exterior graph.
    for R in subs[63^L]:
        # q=|E \ A|. For tight i, its second count is EXACTLY
        # q + |(R \ D_i) ∪ T_i|. Elsewhere we only use q as an upper bound.
        # Each b has a predecessor i and at most d_i+5-1 <= 9 external targets.
        q = min([45]+[5-bc((R&~D[i])|T[i]) for i in bits[L]])
        if q<0 or (L and q+bc(R)<5): continue
        best=max(best,2)
        dom = [list(range(6-d[i],6-int(bool(R>>i&1)))) for i in range(6)]
        if any(not a for a in dom): continue
        if 30 > 10+5*q+sum(5-min(dom[z]) for z in bits[R]): continue
        best=max(best,3)
        valid = True
        while True:
            lo = list(map(min,dom))
            newdom = []
            for i in range(6):
                opts = []
                Ri = R & ~(1<<i)
                for m in dom[i]:
                    # Full row: gap at most two. Retain all m children in B
                    # and an arbitrary proper subset X of its internal children.
                    if d[i]+m-2 > 5-m+q+bc((Ri|T[i])&~D[i]): continue
                    if any(m+bc(X) > 5-m+q+bc((Ri|U[X])&~(X|1<<i))
                           for X in subs[D[i]] if X!=D[i]): continue
                    budget = d[i]+m-1-bc(T[i])
                    forcedB = max(0,max(lo[z] for z in bits[D[i]])-m)
                    if budget<forcedB: continue
                    # The m children in B need 6m arcs. Internal pairs cost
                    # at most C(m,2); each B -> z in A uses a missing z -> B.
                    free = m*(m-1)//2 + sum(min(m,5-lo[z]) for z in
                                             bits[Ri&(D[i]|T[i])])
                    # At most 'budget' more distinct second targets are usable.
                    caps = [m]*(q+5-m) + [min(m,5-lo[z]) for z in
                                           bits[Ri&~(D[i]|T[i])]]
                    if 6*m > free+sum(sorted(caps,reverse=True)[:budget]): continue
                    opts.append(m)
                newdom.append(opts)
            if any(not a for a in newdom):
                valid=False
                break
            if newdom==dom: break
            dom=newdom
        if not valid: continue
        best=max(best,4)
        lo=list(map(min,dom))
        # Upper bounds on ordered external degrees e_(1) <= ... <= e_(5).
        rank = []
        for j in range(1,6):
            ub = min(q,9)
            for i in range(6):
                if lo[i]>=j:
                    ub=min(ub,max(d[i]+m-1-bc(T[i])-
                          max(0,max(lo[z] for z in bits[D[i]])-m) for m in dom[i]))
            rank.append(ub)
        assert rank==sorted(rank)
        if any(6*j > j*(j-1)//2+j*(5-j)+sum(min(j,5-lo[z]) for z in bits[R])
               +sum(rank[:j]) for j in range(1,6)): continue
        best=5
        break
    for j in range(2,best+1): passed(stages[j])

assert len(ids[stages[0]])==8132 and len(ids[stages[1]])==4587
for s in stages:
    digest=hashlib.sha256("".join(f"{i}\n" for i in ids[s]).encode()).hexdigest()
    print(s,len(ids[s]),counts[s],[strata[s,j] for j in range(7)],digest)
print("first / last survivors:",ids[stages[-1]][:10],ids[stages[-1]][-10:])
```
