```python
from itertools import combinations
from math import comb
from collections import Counter, deque
from functools import reduce
from operator import xor

# H is the largest matching in a single nonzero parity direction on
# the squarefree residual. If every directional count is <= H, its
# total deficiency from H is E. Nonprincipal Walsh squares are even
# squares in [n-2H-2E,n-2H+2E]. Check their required Parseval sum.
for m in range(9, 2, -1):
    n = 42 - 2*m
    for H in range((comb(n, 2)+62)//63, n//2+1):
        E = 63*H - comb(n, 2)
        squares = [v*v for v in range(0,n+1,2)
                   if abs(v*v-(n-2*H)) <= 2*E]
        target = 64*n - n*n
        reach = 1
        for _ in range(63):
            reach = reduce(int.__or__, (reach << s for s in squares), 0)
            reach &= (1 << (target+1))-1
        if (reach >> target) & 1:
            break
    u = m//2 + max(0,(n-2*H-8+3)//4)
    print("m,n,forced H,outside quartets,excluded by first census:",
          m,n,H,u,H>=12 or (H>=11 and u>=2) or (H>=10 and u>=4),
          flush=True)

def mask(xs):
    return sum(1 << x for x in xs)
def pts(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def planes(s):
    A = list(pts(s))
    return [mask((a,b,c,a^b^c)) for a,b,c in combinations(A,3)
            if a^b^c > c and s & (1 << (a^b^c))]
def two(L):
    return any(not (p&q) for i,p in enumerate(L) for q in L[i+1:])
def three(L):
    for i,p in enumerate(L):
        if two([q for q in L[i+1:] if not (p&q)]):
            return True
    return False

# If 16 distinct residual parities have no three disjoint planes,
# removing two disjoint planes leaves an eight-cap. Run the exact
# two-plane repacking test at each of the two eight-cap types.
allp = planes((1<<64)-1)
for extra, circ in [(15,6),(63,8)]:
    A = [0,1,2,4,8,16,32,extra]
    R = mask(A)
    circuit = set(A) if circ == 8 else {0,1,2,4,8,15}
    gens = []
    for group in (sorted(circuit),sorted(set(A)-circuit)):
        for a,b in zip(group,group[1:]):
            f = lambda x: b if x==a else a if x==b else x
            trans = [f(0)]
            for j in range(6):
                col = f(1<<j)^f(0)
                trans += [x^col for x in trans]
            assert all(trans[x]==f(x) for x in A) and len(set(trans))==64
            gens.append(trans)
    bad = [p for p in allp if not (p&R) and not two(planes(R|p))]
    ix = {p:i for i,p in enumerate(bad)}
    maps = [[ix[mask(g[x] for x in pts(p))] for p in bad] for g in gens]
    unseen = set(range(len(bad)))
    pair_count = 0
    balanced_count = 0
    examples = []
    while unseen:
        i = min(unseen)
        orbit = {i}
        queue = deque([i])
        while queue:
            v = queue.popleft()
            for g in maps:
                w = g[v]
                if w not in orbit:
                    orbit.add(w)
                    queue.append(w)
        unseen -= orbit
        p = bad[i]
        fails = balanced = 0
        for q in bad:
            if p&q:
                continue
            S = R|p|q
            if three(planes(S)):
                continue
            fails += 1
            if circ != 8:
                continue
            # At m=3, H=10 forces all 63 directional matchings
            # to have size 10, hence every nonprincipal Walsh
            # coefficient has square 16. After removing the ten
            # d-pairs, all characters odd on d are unchanged.
            # Inverting their squared coefficients requires
            # h_S(e) = h_S(e^d) for e outside {0,d}.
            h = [0]*64
            for x,y in combinations(pts(S),2):
                h[x^y] += 1
            ds = [d for d in range(1,64) if h[d]==0 and
                  all(h[e]==h[e^d] for e in range(1,64) if e!=d)]
            if ds:
                balanced += 1
                if len(examples)<2:
                    examples.append((list(pts(S)),ds))
        print("cap circuit",circ,"first-plane orbit",len(orbit),
              "nonrepackable second planes",fails,
              "with an admissible bent direction",balanced, flush=True)
        pair_count += fails*len(orbit)
        balanced_count += balanced*len(orbit)
    assert pair_count%2==balanced_count%2==0
    print("cap circuit",circ,"unordered failing plane pairs",pair_count//2,
          "direction-qualified",balanced_count//2,"examples",examples,flush=True)
```
