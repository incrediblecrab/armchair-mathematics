```python
from itertools import combinations
from collections import defaultdict
from functools import lru_cache

# Compress the UNSAT certificates: look for contradictions that do not even
# use the outer edge, so one proof works for both colors and several deletions.
U = ["000011","001111","111111","111111"]
V = ["111111","110111","001111","001111","000011","000001"]
W = ["1111","1111","1110","1110","1100","1100"]
B = [[False]*20 for _ in range(20)]
for i,j in combinations(range(20),2):
    if i < 4 <= j < 10:
        b = U[i][j-4] == "1"
    elif 4 <= i < 10 <= j < 16:
        b = V[i-4][j-10] == "1"
    elif 10 <= i < 16 <= j:
        b = W[i-10][j-16] == "1"
    elif i < 4 and j >= 16:
        b = not any(U[i][k] == V[k][h] == W[h][j-16] == "1"
                    for k in range(6) for h in range(6))
    else:
        b = (i < 4 and 10 <= j < 16) or (4 <= i < 10 and j >= 16)
    B[i][j] = B[j][i] = b

FULL = (1<<20)-1
def mask(s):
    return sum(1<<v for v in s)
def members(m):
    return [v for v in range(20) if m>>v&1]

# A key is (extreme, type of constraint, smaller spoke, larger spoke);
# repeating a spoke denotes a unit clause. 'P' is positive, 'N' negative.
witness = defaultdict(list)
domain = defaultdict(int)
def add(key,t,S):
    m = mask(S)
    witness[key].append((t,S,m))
    domain[key] |= FULL ^ m

for side in ("L","R"):
    extreme = -1 if side == "L" else 20
    for S in combinations(range(20),6):
        T = sorted((*S,extreme))
        for t,order in [("D",(0,6,1,5,2,4,3)),("R",(6,0,5,1,4,2,3))]:
            seq = [T[i] for i in order]
            spokes = []
            for a,b in zip(seq,seq[1:]):
                if a == extreme or b == extreme:
                    spokes.append(b if a == extreme else a)
                elif B[a][b]:
                    break
            else:
                add((side,"P",min(spokes),max(spokes)),t,S)
    for a,b,c in combinations(range(20),3):
        if B[a][b] and B[b][c]:
            add((side,"N",a,c),"C",(a,b,c))

patterns = {}
for (side,sign,q,r),valid in list(domain.items()):
    if sign != "P":
        continue
    for p in range(20):
        keys = tuple(dict.fromkeys([(side,"P",p,p),(side,"P",q,r),
                                    (side,"N",min(p,q),max(p,q)),
                                    (side,"N",min(p,r),max(p,r))]))
        m = FULL
        for key in keys:
            m &= domain[key]
        if m:
            patterns[side,p,q,r] = (m,keys)

def cover(candidates):
    # One representative per maximal deletion domain suffices.
    best = {}
    for key,m in candidates:
        if m:
            best.setdefault(m,key)
    masks = sorted(best,key=lambda m:(-m.bit_count(),m))
    maximal = []
    for m in masks:
        if not any((m&n)==m for n in maximal):
            maximal.append(m)
    goal = 0
    for m in maximal:
        goal |= m
    @lru_cache(None)
    def f(left):
        if not left:
            return ()
        i = min(members(left),key=lambda j:sum((m>>j)&1 for m in maximal))
        return min(((best[m],)+f(left&~m) for m in maximal if m>>i&1),key=len)
    return goal,f(goal)

goal,selected = cover((k,m) for k,(m,_) in patterns.items())
print("Deletions excluded by an outer-independent short contradiction:",members(goal))
print("Uncovered (both colors already excluded in turn 1):", members(FULL^goal))
print("A minimum cover by such spoke patterns:",len(selected))
for pat in selected:
    m,keys = patterns[pat]
    print("extreme,p,q,r =",pat,"works for deletions",members(m))
    for key in keys:
        _,wits = cover(((t,S),(FULL^used)&m) for t,S,used in witness[key])
        print("  ",key[1:], "witnesses (add named extreme):",wits)
```
