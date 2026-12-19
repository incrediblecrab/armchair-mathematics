```python
from collections import Counter
from itertools import combinations, permutations
from math import gcd
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Exhaust cyclically symmetric matchings with one orbit of pentagons,
# then break the covering symmetry by changing the port order at one
# pentagon in every possible way. No symmetry is imposed on the colors.
def edge(a, b):
    return min(a, b), max(a, b)

def canon(p):
    p = tuple(p)
    return min(a[i:] + a[:i] for a in (p, p[::-1]) for i in range(5))

orders = sorted({canon(p) for p in permutations(range(5))})
identity = tuple(range(5))
assert len(orders) == 12 and orders[0] == identity

def bases(q):
    # Translation sends (b,i) to (b+1,i). A translation-invariant
    # matching acts on the five slots by an involution. A fixed slot
    # joins opposite blocks; >=3 fixed slots give an ineligible cut
    # around two blocks. Rotate the unique fixed slot to 0.
    units = [k for k in range(1, q) if gcd(k, q) == 1]
    result = set()
    for j in (2, 3, 4):
        a, b = sorted({2, 3, 4} - {j})
        f = [0]*5
        f[1], f[j], f[a], f[b] = j, 1, b, a
        for x in range(1, q):
            for y in range(1, q):
                d = [q//2]*5
                d[1], d[j], d[a], d[b] = x, -x, y, -y
                result.add(min(tuple(((s*f[(s*i)%5])%5, (k*d[(s*i)%5])%q)
                                     for i in range(5))
                               for s in (-1, 1) for k in units))
    return sorted(result)

def ports(q, base):
    J = []
    for b in range(q):
        for i, (h, d) in enumerate(base):
            v = ((b+d)%q, h)
            assert base[h] == (i, (-d)%q)
            if (b, i) < v:
                J.append(((b, i), v))
    assert len(J)*2 == 5*q
    return J

def quotient_ok(q, J):
    H = nx.Graph()
    H.add_nodes_from(range(q))
    for (a, i), (b, j) in J:
        assert a != b
        if H.has_edge(a, b):
            H[a][b]['weight'] += 1
        else:
            H.add_edge(a, b, weight=1)
    return nx.is_connected(H) and nx.stoer_wagner(H, weight='weight')[0] >= 5

def no_square(M):
    by_pair = {}
    for u, v in M:
        a, i = divmod(u, 5)
        b, j = divmod(v, 5)
        prev = by_pair.setdefault((a, b), [])
        if any((i-h)%5 in (1, 4) and (j-k)%5 in (1, 4) for h,k in prev):
            return False
        prev.append((i, j))
    return True

def candidates(q):
    seen = set()
    for base in bases(q):
        J = ports(q, base)
        if not quotient_ok(q, J):
            continue
        for p in orders:
            def vertex(b, i):
                return 5*b + (p.index(i) if b == 0 else i)
            M = tuple(sorted(edge(vertex(a,i), vertex(b,j)) for (a,i),(b,j) in J))
            if M not in seen and no_square(M):
                seen.add(M)
                yield base, p, M
    # Exact cut filter: rounding each split pentagon to its majority
    # side removes >=2 crossing rim edges and moves <=2 join endpoints.
    # A cut <=4 thus rounds to a trivial quotient cut. Its disappearing
    # shore had <=4 vertices, since at most two pentagons were split.
    # A cycle there would have to be a square through two parallel joins.

def line_pairs(E, n):
    inc = [set() for _ in range(n)]
    for i, (u, v) in enumerate(E):
        inc[u].add(i)
        inc[v].add(i)
    line = [(inc[u] | inc[v])-{i} for i,(u,v) in enumerate(E)]
    near = [(i,j) for i,S in enumerate(line) for j in sorted(S) if j<i]
    far = [(i,j) for i,S in enumerate(line)
           for j in sorted(set.union(*(line[k] for k in S))-S) if j<i]
    return near, far

def formula(m, p, weak, near, far):
    f = []
    for i in range(m):
        row = list(range(1+p*i, 1+p*(i+1)))
        f.append(row)
        f.extend([-a,-b] for a,b in combinations(row,2))
    f.extend([-1-p*i-c,-1-p*j-c] for i,j in near for c in range(p))
    f.extend([-1-p*i-c,-1-p*j-c] for i,j in far for c in range(weak,p))
    return f

def solve(f, m, p, budget=None):
    with Solver(name='g4', bootstrap_with=f) as s:
        if budget is None:
            ok = s.solve()
        else:
            s.conf_budget(budget)
            ok = s.solve_limited()
        if ok is not True:
            return ok, None
        pos = set(x for x in s.get_model() if x > 0)
    return True, [next(c for c in range(p) if 1+p*i+c in pos) for i in range(m)]

def verify(E, C, weak=2, p=6):
    assert len(C)==len(E)==len(set(E)) and set(C)<=set(range(p))
    for c in range(p):
        F = {e for e,a in zip(E,C) if a==c}
        U = {v for e in F for v in e}
        assert len(U)==2*len(F)
        if c>=weak:
            assert {e for e in E if e[0] in U and e[1] in U}==F

def profile(n, E, C):
    strong, mc = [0]*n, [-1]*n
    for (u,v), c in zip(E,C):
        if c>=2:
            strong[u] |= 1<<c
            strong[v] |= 1<<c
    for (u,v), c in zip(E[n:],C[n:]):
        mc[u]=mc[v]=c
    mask = sum(1<<(n*u+v) for u,v in combinations(range(n),2)
               if u//5!=v//5 and mc[u]==mc[v]
               and not (strong[u]&strong[v]&~(1<<mc[u])))
    return mask, mc, C[:n]

def lookup(profiles, bits, n, E):
    for mask,mc,rc in profiles:
        if not bits & ~mask:
            C = rc+[mc[u] for u,v in E[n:]]
            verify(E,C)
            return C
    return None

start = monotonic()
for q in (8, 10, 12, 14):
    n, m = 5*q, 15*q//2
    R = [edge(5*b+i,5*b+(i+1)%5) for b in range(q) for i in range(5)]
    # At most one strong rim edge in each pentagon. At least one is
    # automatic, since an odd cycle is not the union of two matchings.
    one = [[1+6*i,2+6*i,1+6*m+i] for i in range(n)]
    one += [[-1-6*m-5*b-i,-1-6*m-5*b-j] for b in range(q)
            for i,j in combinations(range(5),2)]
    profiles, breaks = [], []
    stats, kinds, printed = Counter(), Counter(), set()
    complete = True
    for base, order, M in candidates(q):
        E = R+list(M)
        assert sorted(v for e in M for v in e)==list(range(n))
        bits = sum(1<<(n*u+v) for u,v in M)
        near, far = line_pairs(E, n)
        f = None
        C = lookup(profiles, bits, n, E)
        if C is None:
            f = formula(m,6,2,near,far)
            ok,C = solve(f,m,6)
            if not ok:
                print("APPARENT FAILURE — proof check required",q,base,order,E,flush=True)
                raise SystemExit
            verify(E,C)
            profiles.append(profile(n,E,C))
            stats['unrestricted_SAT'] += 1
        else:
            stats['unrestricted_profile'] += 1

        ok,T = solve(formula(m,3,3,near,()),m,3)
        cls = 'I' if ok else 'II'
        if ok:
            verify(E,T,3,3)
        B = C if sum(c>=2 for c in C[:n])==q else lookup(breaks,bits,n,E)
        if B is None:
            if f is None:
                f = formula(m,6,2,near,far)
            minimal,B = solve(f+one,m,6,budget=15000)
            if B is not None:
                breaks.append(profile(n,E,B))
        else:
            minimal = True
            if B is C:
                breaks.append(profile(n,E,B))
        if B is not None:
            verify(E,B)
            assert all(sum(c>=2 for c in B[5*b:5*b+5])==1 for b in range(q))
        tag = {True:'one',False:'extra',None:'break-budget'}[minimal]
        category = ('symmetric' if order==identity else 'one-defect',cls,tag)
        kinds[category] += 1
        if category not in printed and (cls=='II' or tag=='extra' or not printed):
            print("example",q,category,"base=(target_slot,offset)",base,
                  "block_0_order",order,"rim_then_sorted_matching",
                  ''.join(map(str,B if B is not None else C)),flush=True)
            printed.add(category)
        if monotonic()-start > 260:
            complete = False
            break
    print("q",q,"complete",complete,"labeled_presentations",dict(kinds),
          "six_color",dict(stats),flush=True)
    if not complete:
        break
```
