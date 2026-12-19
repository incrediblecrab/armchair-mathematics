```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pysat.solvers import Minisat22

P = tuple(permutations(range(3)))
L, R = (1, 4, 5), (1, 3, 7)
survivors = (1, 3, 4, 5, 6, 7, 8, 9)
internal = {(1,6):2, (3,4):2, (3,8):0, (4,9):1, (5,7):2,
            (5,8):1, (6,8):3, (6,9):4, (7,9):0}
rim = (0, 1, 1, 2, 0)
spoke = (3, 4, 4, 5, 3)

def edge(u, v):
    return (u, v) if u < v else (v, u)

pet = {edge(i, (i+1)%5) for i in range(5)}
pet |= {(i, i+5) for i in range(5)}
pet |= {edge(5+i, 5+(i+2)%5) for i in range(5)}
assert set(internal) == {e for e in pet if 0 not in e and 2 not in e}
for v, side in [(0,L), (2,R)]:
    assert tuple(sorted(y for e in pet if v in e for y in e if y != v)) == side

def graph(twist):
    E, C = [], []
    def add(u, v, c):
        E.append(edge(u, v))
        C.append(c)
    for i in range(5):
        h = 3*i
        j = (i+1)%5
        f = {v:20+8*i+k for k,v in enumerate(survivors)}
        add(15+i, 15+(i+2)%5, rim[i])
        add(h, 15+i, spoke[i])
        add(h+1, h+2, 5)
        for (u,v), c in sorted(internal.items()):
            add(f[u], f[v], c)
        for k,v in enumerate(L):
            add(f[v], h+twist[2*i][k], 0)
        for k,v in enumerate(R):
            add(f[v], 3*j+twist[2*i+1][k], 1)
    assert len(set(E)) == len(E) == 90
    return E, C

def verify(E, C):
    assert len(E) == len(C) and all(0 <= c < 6 for c in C)
    for c in range(6):
        F = {e for e,k in zip(E,C) if k == c}
        U = {v for e in F for v in e}
        assert len(U) == 2*len(F)
        if c >= 2:
            assert {e for e in E if e[0] in U and e[1] in U} == F

def var(i,c):
    return 6*i+c+1

base = []
for i in range(90):
    row = [var(i,c) for c in range(6)]
    base.append(row)
    base.extend((-x,-y) for x,y in combinations(row,2))

@lru_cache(None)
def bans(i,j,adjacent):
    return tuple((-var(i,c),-var(j,c)) for c in range(0 if adjacent else 2,6))

cnf_sizes = Counter()
def solve(twist, hint):
    E, C = graph(twist)
    inc = [[] for _ in range(60)]
    for i,(u,v) in enumerate(E):
        inc[u].append(i)
        inc[v].append(i)
    assert all(len(s) == 3 for s in inc)
    line = [(set(inc[u]) | set(inc[v])) - {i} for i,(u,v) in enumerate(E)]
    clauses = base.copy()
    for i,N in enumerate(line):
        near = set(N)
        for j in N:
            near.update(line[j])
        for j in near:
            if j > i:
                clauses.extend(bans(i,j,j in N))
    with Minisat22(bootstrap_with=clauses) as s:
        if hint:
            # Decision preferences only: no clauses or assumptions fix colors.
            s.set_phases([var(i,c) if C[i] == c else -var(i,c)
                          for i in range(90) for c in range(6)])
        if not s.solve():
            print("UNSAT candidate, not certified:", twist, E, flush=True)
            raise RuntimeError("requires proof checking")
        model = {x for x in s.get_model() if x > 0}
    assert all(sum(var(i,c) in model for c in range(6)) == 1 for i in range(90))
    verify(E, [next(c for c in range(6) if var(i,c) in model) for i in range(90)])
    verify(E, C)
    cnf_sizes[len(clauses)] += 1
    return E, C

# Ordered fragment symmetry swaps the two noncommon terminals on BOTH sides.
# Reversing a fragment exchanges sides preserving sorted terminal indices.
flip = (0,1,2,7,5,4,6,3,9,8)
rev = tuple(5*(v//5)+(2-v%5)%5 for v in range(10))
for m in (flip,rev):
    assert {edge(m[u],m[v]) for u,v in pet} == pet
assert tuple(flip[v] for v in L) == (L[0],L[2],L[1])
assert tuple(flip[v] for v in R) == (R[0],R[2],R[1])
assert tuple(rev[v] for v in L) == R and tuple(rev[v] for v in R) == L

def sign(t):
    return sum(a>b for a,b in combinations(t,2)) % 2

decode = {(t[0],sign(t)):t for t in P}
swap = (0,2,1)

# A twist at one incidence is determined by common-terminal image and sign.
# Successively clear signs 0..8: even links flip a fragment, odd links
# interchange b,c at a host vertex. Only the latter changes terminal images.
def normal(d, signs):
    d, signs = list(d), list(signs)
    for j in range(9):
        if signs[j]:
            signs[j] = 0
            signs[j+1] ^= 1
            if j % 2:
                d[j],d[j+1] = swap[d[j]],swap[d[j+1]]
    return tuple(d), signs[9]

uniform = set()
union = {}
for p,q in product(P,repeat=2):
    twist = (p,q)*5
    E,C = solve(twist, False)
    uniform.add(normal([t[0] for t in twist],[sign(t) for t in twist]))
    for e,c in zip(E,C):
        assert union.setdefault(e,c) == c
print("uniform unrestricted SAT and full-graph verified: 36/36", flush=True)

# Strong classes do not depend on any permutation. Check inducedness even
# in the union containing every join edge that ANY twist could introduce.
for c in range(2,6):
    F = {e for e,k in union.items() if k == c}
    U = {v for e in F for v in e}
    assert len(U) == 2*len(F)
    assert {e for e in union if e[0] in U and e[1] in U} == F
print("union edges:",len(union),"template class sizes:",[C.count(c) for c in range(6)],
      "internal word:", ''.join(str(internal[e]) for e in sorted(internal)), flush=True)

def neighbors(key):
    d,p = key
    s = (0,)*9 + (p,)
    # Residual simultaneous flip, host rotation, host reflection.
    yield tuple(swap[v] for v in d),p
    yield normal(d[2:]+d[:2],s[2:]+s[:2])
    yield normal(d[::-1],s[::-1])

seen = set()
orbit_hist = Counter()
uniform_orbits = nonuniform_orbits = 0
for d in product(range(3),repeat=10):
    for p in (0,1):
        key = d,p
        if key in seen:
            continue
        orb, stack = {key}, [key]
        while stack:
            for n in neighbors(stack.pop()):
                if n not in orb:
                    orb.add(n)
                    stack.append(n)
        assert not (orb & seen)
        seen.update(orb)
        orbit_hist[len(orb)] += 1
        if orb & uniform:
            uniform_orbits += 1
        else:
            twist = tuple(decode[v,p if j == 9 else 0] for j,v in enumerate(d))
            solve(twist, True)
            nonuniform_orbits += 1

assert len(seen) == 2*3**10
# For each normalized key the first nine original signs are free;
# reversing their normalization uniquely recovers the original images.
assert len(seen)*2**9 == 6**10
print("normalized states:",len(seen),"labeled presentations:",len(seen)*2**9)
print("orbits under verified symmetries:",sum(orbit_hist.values()),
      "containing uniform:",uniform_orbits,"nonuniform only:",nonuniform_orbits)
print("normalized orbit size histogram:",sorted(orbit_hist.items()))
print("unrestricted SAT solves by clause count:",sorted(cnf_sizes.items()))
print("ALL PASS")
```
