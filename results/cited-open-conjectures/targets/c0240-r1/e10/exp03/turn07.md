```python
from collections import Counter
from itertools import combinations, permutations
from random import Random

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def subs(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y-1) & x

def translates(n, D):
    return [tuple((x+h) % n for x in D) for h in range(n)]

def columns(n, k, constraints, attempts, seed):
    rng = Random(seed)
    C = list(dict.fromkeys(tuple(sorted(c)) for c in constraints))
    inc = [[j for j,c in enumerate(C) if i in c] for i in range(n)]
    for trial in range(attempts):
        v = [0]*n
        initial = rng.choice(C)
        for j,x in enumerate(initial):
            v[x] = 1 << j
        spans = []
        for c in C:
            span = {0}
            for x in c:
                if v[x]:
                    span |= {a ^ v[x] for a in span}
            spans.append(span)
        order = [x for x in range(n) if not v[x]]
        rng.shuffle(order)
        for x in order:
            bad = set().union(*(spans[j] for j in inc[x]))
            choices = [a for a in range(1,1 << k) if a not in bad]
            if not choices:
                break
            v[x] = rng.choice(choices)
            for j in inc[x]:
                spans[j] |= {a ^ v[x] for a in spans[j]}
        else:
            assert all(len(span) == 1 << k for span in spans)
            return v
    return None

def dual(v):
    piv, null = {}, []
    for i,t in enumerate(v):
        w = 1 << i
        while t and (j := t.bit_length()-1) in piv:
            t ^= piv[j][0]
            w ^= piv[j][1]
        if t:
            piv[t.bit_length()-1] = (t,w)
        else:
            null.append(w)
    return [sum(1 << j for j,w in enumerate(null) if w >> i & 1)
            for i in range(len(v))]

def verify(n,D,v):
    counts = []
    for h in translates(n,D):
        sums = {0}
        for i in h:
            sums |= {a ^ v[i] for a in sums}
        counts.append(len(sums))
    assert counts == [1024]*n
    print("GLOBAL certificate n,D,ten-bit columns,translate XOR-image histogram:",
          n,D,tuple(v),dict(Counter(counts)),flush=True)

for n,s,a,b,c in [(14,1,4,8,11),(14,2,1,8,9),(17,1,4,9,13)]:
    D = tuple(sorted((x+j*s)%n for x,l in zip((0,a,b,c),(3,3,2,2)) for j in range(l)))
    B = tuple(sorted(set(range(n))-set(D)))
    v = columns(n,len(B),translates(n,B),50000,20261202)
    assert v is not None
    verify(n,D,dual(v))

D = (0,1,4,7,9,10,12,18,21,22)
# Each translate uses two of the three mod-3 fibers, five points in each.
# Try three pairwise complementary five-dimensional spaces in dimension ten.
shapes = [tuple(x//3 for x in D if x%3 == i) for i in (0,1)]
v = columns(9,5,translates(9,shapes[0])+translates(9,shapes[1]),8000,2709)
if v is not None:
    print("fiber bases on nine positions",v,"local shapes",shapes)
    verify(27,D,[(v[i//3],v[i//3]<<5,v[i//3]^(v[i//3]<<5))[i%3] for i in range(27)])
else:
    v = columns(27,10,translates(27,D),2000,2709)
    if v is not None:
        verify(27,D,v)
    else:
        print("No global binary certificate found for n=27 in the allotted trials.")

# Independently certify the exact filtered optimum 75 without a min-cut solver:
# try to partition all eligible omissions into 75 pairwise-INCOMPATIBLE groups.
# Rotating by 9 reduces the only large matching to a 21-by-25 matching.
H = [sum(1<<i for i in h) for h in translates(27,D)]
K = (H[0],H[9],H[18])
def rot(x):
    return ((x<<9) & ((1<<27)-1)) | (x>>18)
pool = set().union(*(set(subs(h)) for h in K))
M = {x:m for x in pool if (m:=sum(1<<j for j,h in enumerate(H) if not x&~h)).bit_count()>=3}
flags = {x:sum(1<<j for j,h in enumerate(K) if not x&~h) for x in M}
A = sorted(x for x in M if flags[x]==6)
B = sorted(x for x in M if flags[x]==1)
common = sorted(x for x in M if flags[x]==7)
print("anchor-only certificate input: flags histogram",sorted(Counter(flags.values()).items()))
assert (len(A),len(B),len(common))==(21,25,8)
adj = [sum(1<<j for j,b in enumerate(B) if not M[a]&M[b]) for a in A]
def matching(rem):
    owner = {}
    def aug(i,seen):
        for j in bits(adj[i]&~rem):
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or aug(owner[j],seen):
                owner[j] = i
                return True
        return False
    if all(aug(i,set()) for i in sorted(range(len(A)),key=lambda i:(adj[i]&~rem).bit_count())):
        return [next(j for j in owner if owner[j]==i) for i in range(len(A))]

def solve_groups():
    dis = [[not M[b]&M[rot(c)] for c in B] for b in B]
    selfok = {j for j in range(25) if dis[j][j]}
    four = sorted(combinations(range(25),4),key=lambda q:-len(selfok.intersection(q)))
    for q in four:
        if not all(any(dis[i][j] for j in q) and any(dis[j][i] for j in q) for i in q):
            continue
        perms = [p for p in permutations(q) if all(dis[i][j] for i,j in zip(q,p))]
        if not perms:
            continue
        tri = next((list(zip(q,p,r)) for p in perms for r in permutations(q)
                    if all(dis[j][k] and dis[k][i] for i,j,k in zip(q,p,r))),None)
        if tri is None:
            continue
        match = matching(sum(1<<j for j in q))
        if match is None:
            continue
        groups = [(x,) for x in common]
        for a,j in zip(A,match):
            b = B[j]
            for _ in range(3):
                groups.append((a,b))
                a,b = rot(a),rot(b)
        for i,j,k in tri:
            groups.append((B[i],rot(B[j]),rot(rot(B[k]))))
        assert len(groups)==75
        assert Counter(x for group in groups for x in group)==Counter(M.keys())
        assert all(not M[x]&M[y] for group in groups for x,y in combinations(group,2))
        tight = [x for x in M if not x&~H[0]]
        assert len(tight)==75 and all(M[x]&M[y]&1 for x in tight for y in tight)
        print("verified exact 75: incompatible group sizes",dict(Counter(map(len,groups))),
              "matched B indices in sorted A order",match,"leftover oriented triples",tri,
              "compatible lower witness: all eligible omissions in host 0",flush=True)
        return
    print("No 75-group certificate of this symmetry-restricted matching form.")
solve_groups()
```
