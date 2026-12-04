```python
from itertools import product, combinations
from collections import Counter
from pysat.solvers import Glucose4

templates = [
    "065 076 017 167 126 236 346 486 458 568",
    "065 076 017 167 126 286 258 235 345 568",
]
templates = [[tuple(map(int, t)) for t in s.split()] for s in templates]

def disk(word):
    n = len(word)
    h = 0
    m = lambda i: 1 + 2*i
    e = lambda i: 2 + 2*i
    p = lambda i: 3 + 2*n + 4*i  # private vertices 3,6,7,8 in order
    w = 3 + 6*n
    z = w + 1
    faces = []
    for i, letter in enumerate(word):
        rev = letter % 2
        a, b = (i+1, i) if rev else (i, i+1)
        local = [h, m(a), e(a), p(i), e(b), m(b), p(i)+1, p(i)+2, p(i)+3]
        for t in templates[letter//2]:
            faces.append(tuple(local[j] for j in (t[::-1] if rev else t)))
    L, R = e(0), e(n)
    faces.extend([(h, L, m(0)), (h, m(n), R)])
    def tip(a, b, c, u):
        faces.extend([(a,b,u), (b,c,u), (c,a,u)])
    square = (h, R, w, L)
    for i in range(4):
        tip(square[i], square[(i+1)%4], z, z+1+i)
    tip(p(0), L, w, z+5)
    tip(e(1), p(0), w, z+6)
    boundary = [e(1)]
    for i in range(1, n):
        boundary.extend([p(i), e(i+1)])
    boundary.append(w)
    return z+7, faces, boundary[::-1], (h, L, w, R, z)

def verify_embedding(V, faces, outer):
    # The proposed walks give an orientable surface if opposite darts pair
    # and every vertex link is a single cycle. Euler then determines the genus.
    succ = [{} for _ in range(V)]
    darts = set()
    assert all(len(f) == 3 for f in faces)
    for f in faces + [outer]:
        assert len(f) == len(set(f))
        for i, v in enumerate(f):
            a, b = f[i-1], f[(i+1)%len(f)]
            assert (v,b) not in darts and a not in succ[v]
            darts.add((v,b))
            succ[v][a] = b
    assert all((b,a) in darts for a,b in darts)
    assert V - len(darts)//2 + len(faces) + 1 == 2
    for ring in succ:
        a = next(iter(ring))
        seen = set()
        while a not in seen:
            seen.add(a)
            a = ring[a]
        assert a == next(iter(ring)) and seen == set(ring)
    reached, stack = {0}, [0]
    while stack:
        for u in succ[stack.pop()]:
            if u not in reached:
                reached.add(u)
                stack.append(u)
    assert len(reached) == V
    return [sorted(ring) for ring in succ]

colors = range(4)
def x(v,c):
    return 4*v + c + 1

def unrestricted(adj):
    F = []
    for v, nb in enumerate(adj):
        F.append([x(v,c) for c in colors])
        F.extend([ -x(v,a), -x(v,b)] for a,b in combinations(colors, 2))
        k = min(len(nb), 3)
        if k:
            for S in combinations(colors, k-1):
                F.append([x(u,c) for u in nb for c in colors if c not in S])
    return F

def checked_model(solver, adj):
    model = set(solver.get_model())
    vals = [[c for c in colors if x(v,c) in model] for v in range(len(adj))]
    assert all(len(cs) == 1 for cs in vals)
    col = [cs[0] for cs in vals]
    assert all(len({col[u] for u in nb}) >= min(len(nb),3) for nb in adj)
    return col

for n in (3,4,5):
    totals, by_first, examples = Counter(), Counter(), {}
    for word in product(range(4), repeat=n):
        V, faces, outer, (h,L,w,R,z) = disk(word)
        adj = verify_embedding(V, faces, outer)
        assert (V,len(faces),len(outer)) == (6*n+11,10*n+20,2*n)
        F = unrestricted(adj)
        # Square tips force h,L,z distinct. Name their colors 0,1,3.
        # If w != h then w must be 2, and both L and R must be 1.
        fixed = [x(h,0), x(L,1), x(z,3)]
        status, witnesses = [], []
        with Glucose4(bootstrap_with=F) as s:
            for equal, extra in [(True, [x(w,0)]), (False, [x(w,2),x(R,1)])]:
                ok = s.solve(assumptions=fixed+extra)
                status.append(int(ok))
                if ok:
                    col = checked_model(s, adj)
                    assert (col[h] == col[w]) == equal and (equal or col[L] == col[R])
                    witnesses.append(''.join(map(str,col)))
                else:
                    witnesses.append('-')
        key = tuple(status)
        totals[key] += 1
        by_first[word[0],key] += 1
        examples.setdefault(key, (''.join(map(str,word)), *witnesses))
        if key == (0,0):
            with Glucose4(bootstrap_with=F, with_proof=True) as s:
                if s.solve():
                    raise AssertionError(("split missed witness",word,checked_model(s,adj)))
                proof = s.get_proof()
                print("UNRESTRICTED UNSAT; proof to check",word,V,len(F),
                      len(proof),proof[-3:],flush=True)
            break
    print("n =",n,"(equality SAT, inequality SAT):",sorted(totals.items()),
          "\nby first letter:", sorted(by_first.items()),
          "\nfirst examples (word, equality witness, inequality witness):",
          examples,flush=True)
    if (0,0) in totals:
        break
```
