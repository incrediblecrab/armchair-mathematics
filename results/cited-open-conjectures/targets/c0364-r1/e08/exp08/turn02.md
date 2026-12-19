```python
from itertools import combinations, combinations_with_replacement
from collections import Counter

# Split an LR row-count array into upper rank-4 triangle A, lower-left
# 4x4 block B, and lower-right rank-4 triangle D. For fixed B the two
# ordinary LR problems (inner shape, content, outer shape) are
# A: (lambda_top, mu_top-col(B), nu_top)
# D: (lambda_tail+row(B), mu_tail, nu_tail).
# The residual inequalities for joining ANY such A,D are computed below.
cells = tuple(range(16))
def profile(a,b):
    return tuple(int(k==a)+int(k==b) for k in cells)

def data(b):
    h = [b[4*i:4*i+4] for i in range(4)]
    row = tuple(map(sum,h))
    col = tuple(map(sum,zip(*h)))
    # Interface with A:
    # lambda_4-lambda_5 + sum_{q<t} A[4,q] >= ca[t].
    ca = tuple(sum(h[0][:t+1]) for t in range(4))
    # Interface with D:
    # mu_4 - sum_{s=5}^i D[s,5] >= dd[i].
    dd = tuple(sum(h[s][3] for s in range(i,4)) for i in range(4))
    # The other joins depend only on lambda gaps, mu gaps and B:
    # column strictness below row 5 for letters <=4;
    # suffix form of ballot below row 4 for adjacent letters <4,<=4.
    lg = tuple(max(sum(h[i][:t+1])-sum(h[i-1][:t])
                   for t in range(4)) for i in range(1,4))
    mg = tuple(max(sum(h[s][t] for s in range(i,4)) -
                   sum(h[s][t+1] for s in range(i+1,4))
                   for i in range(4)) for t in range(3))
    return row,col,ca,dd,tuple(max(0,x) for x in lg+mg)

P = tuple(profile(a,b) for a,b in combinations_with_replacement(cells,2))
info = {b:data(b) for b in P}
def le(u,v):
    return all(x<=y for x,y in zip(u,v))

def half(u,v):
    w = tuple(x+y for x,y in zip(u,v))
    return None if any(x%2 for x in w) else tuple(x//2 for x in w)

def closure(S):
    S = set(S)
    steps = []
    while True:
        ds = [info[b] for b in S]
        gaps = tuple(map(max,zip(*(d[4] for d in ds))))
        rows = {d[0] for d in ds}
        cols = {d[1] for d in ds}
        # If a margin is an integral midpoint, sum the two smaller LR
        # tableaux. Saturation at rank four supplies an integral tableau
        # at the midpoint. This is used only when its interface RHS is
        # zero, where every tableau of the smaller boundary suffices.
        newrows = {half(u,v) for u,v in combinations_with_replacement(rows,2)}
        newcols = {half(u,v) for u,v in combinations_with_replacement(cols,2)}
        add = set()
        for b in P:
            if b in S: continue
            row,col,ca,dd,need = info[b]
            if not le(need,gaps): continue
            aok = ((not any(ca) and col in newcols) or
                   any(d[1]==col and le(ca,d[2]) for d in ds))
            dok = ((not any(dd) and row in newrows) or
                   any(d[0]==row and le(dd,d[3]) for d in ds))
            if aok and dok:
                add.add(b)
        if not add: return S,steps
        steps.append(len(add))
        S.update(add)

counts, first = Counter(), Counter()
weakest = None
for i,k in combinations(range(4),2):
    for j,l in combinations(range(4),2):
        corners = (4*i+j,4*i+l,4*k+j,4*k+l)
        for missing in corners:
            start = {profile(t,t) for t in corners if t!=missing}
            forced,steps = closure(start)
            counts[len(forced)] += 1
            first[steps[0] if steps else 0] += 1
            if weakest is None or len(forced)<weakest[0]:
                names = lambda b: [(5+t//4,1+t%4) for t in cells for _ in range(b[t])]
                weakest = (len(forced),[names(b) for b in sorted(start)],
                           [names(b) for b in sorted(forced-start)],steps)
print("All rectangle/omission choices:", sum(counts.values()))
print("Number of universally forced base profiles:", sorted(counts.items()))
print("New profiles on first pass:",sorted(first.items()))
print("Weakest case (row,letter are one-based):",weakest)
assert min(counts)>=4
```
