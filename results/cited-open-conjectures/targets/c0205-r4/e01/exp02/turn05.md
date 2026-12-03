```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22
from scipy.optimize import linear_sum_assignment

# Exhaust the next order, k=3, n=10, using a rectangle formulation
# independent of the incremental slack and forced-edge implementations.
start = monotonic()
k = 3

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def transpose(rows, width):
    return tuple(sum(1 << i for i, t in enumerate(rows) if t >> j & 1)
                 for j in range(width))

def unions(rows):
    z = [0] * (1 << len(rows))
    for u in range(1, len(z)):
        b = u & -u
        z[u] = z[u ^ b] | rows[b.bit_length()-1]
    return z

def shapes(n):
    ans = []
    for a in range(k+1, n+1):
        for b in range(a, n-a+1):
            p, r, c = n-a-b, n-a, n-b
            for q in range(max(0,k-p), (k+1)*a+1):
                lower = max(0, (k+2)*r-(k+1)*b+q, (k+2)*c-(k+1)*a+q)
                for h in range(lower, min(r*c, r+c-1+p)+1):
                    ans.append((a,b,p,q,h))
    return ans

@lru_cache(None)
def components(s):
    trees = [nx.empty_graph(1)] if s == 1 else nx.nonisomorphic_trees(s)
    result = {}
    for G in trees:
        colors = nx.bipartite.color(G)
        for t in (0,1):
            left = sorted(i for i in G if colors[i] == t)
            right = sorted(set(G)-set(left))
            def rooted(v, parent):
                return ("(" + str(int(colors[v] == t)) +
                        "".join(sorted(rooted(w,v) for w in G[v] if w != parent)) + ")")
            code = min(rooted(v,None) for v in G)
            rows = tuple(sum(1 << j for j,w in enumerate(right) if G.has_edge(i,w))
                         for i in left)
            result[code] = (code, len(left), len(right), rows)
    return tuple(result.values())

@lru_cache(None)
def skeletons(r,c,h):
    s = r+c
    if h == s-1:
        return tuple(rows for _,l,u,rows in components(s) if (l,u) == (r,c))
    assert h == s-2
    ans = []
    for x in range(1,s//2+1):
        for name,l,u,A in components(x):
            for name2,ll,uu,B in components(s-x):
                if x == s-x and name > name2:
                    continue
                if (l+ll,u+uu) == (r,c):
                    ans.append(A + tuple(v << u for v in B))
    return tuple(ans)

def rectangles(l,r,shift=0):
    return [[sum(v << (shift+r*i) for i in bits(u)) for v in range(1 << r)]
            for u in range(1 << l)]

@lru_cache(None)
def patterns(n,b,L):
    # L: fixed low-low block. T: high-high block, supplied separately.
    # X,I are subsets of low/high left; Y,J are subsets of low/high right.
    a = len(L)
    r,c = n-a,n-b
    A = rectangles(a,c)
    C = rectangles(r,b,a*c)
    N = unions(L)
    Lt = transpose(L,b)
    needX = [max((k+1-L[i].bit_count() for i in bits(x)),default=0)
             for x in range(1 << a)]
    needY = [max((k+1-Lt[j].bit_count() for j in bits(y)),default=0)
             for y in range(1 << b)]
    bysize = defaultdict(list)
    for y in range(1 << b):
        bysize[y.bit_count()].append(y)
    groups = []
    for I in range(1 << r):
        for J in range(1 << c):
            ni,nj = I.bit_count(),J.bit_count()
            rem = n-k+1-ni-nj
            if rem < 0:
                continue
            opts = []
            for X in range(1 << a):
                nxv = X.bit_count()
                if not (I or X) or needX[X] > c-nj:
                    continue
                for Y in bysize[rem-nxv]:
                    if not (J or Y) or N[X] & Y or needY[Y] > r-ni:
                        continue
                    opts.append((nxv,rem-nxv,A[X][J] | C[I][Y]))
            if opts:
                groups.append((I,J,opts))
    return groups

@lru_cache(maxsize=32768)
def ids(x):
    return tuple(i+1 for i in bits(x))

def atleast(block,d):
    if d <= 0:
        return []
    if d > len(block):
        return [[]]
    return list(combinations(block, len(block)-d+1))

def matblock(l,r,shift):
    return [[1+shift+i*r+j for j in range(r)] for i in range(l)]

def formula(n,b,L,T,require_mixed_matching):
    a,r,c = len(L),len(T),n-b
    A,C = matblock(a,c,0),matblock(r,b,a*c)
    Lt,Tt = transpose(L,b),transpose(T,c)
    cnf = []
    for block, req in ([(A[i], k+1-L[i].bit_count()) for i in range(a)] +
                       [([C[i][j] for i in range(r)], k+1-Lt[j].bit_count())
                        for j in range(b)]):
        cnf.extend(atleast(block,req))
        cnf.extend(atleast([-x for x in block],len(block)-req))
    for i in range(r):
        cnf.extend(atleast(C[i],k+2-T[i].bit_count()))
    for j in range(c):
        cnf.extend(atleast([A[i][j] for i in range(a)],k+2-Tt[j].bit_count()))
    if [] in cnf:
        return "degree_impossible", None

    hits = set()
    if require_mixed_matching:
        # With p=0, a cost-zero perfect matching is precisely a perfect
        # matching in each of the two square mixed blocks.
        assert (a,b) == (c,r)
        for d,shift in ((a,0),(b,a*c)):
            mat = rectangles(d,d,shift)
            for x in range(1,1 << d):
                for y in range(1,1 << d):
                    if x.bit_count()+y.bit_count() == d+1:
                        hits.add(mat[x][y])

    capX = [min((a-max(0,k+2-Tt[j].bit_count()) for j in bits(J)), default=a)
            for J in range(1 << c)]
    capY = [min((b-max(0,k+2-T[i].bit_count()) for i in bits(I)), default=b)
            for I in range(1 << r)]
    union = unions(T)
    repeat = [0]*len(union)
    for I in range(1,len(union)):
        bit = I & -I
        repeat[I] = repeat[I ^ bit] | (union[I ^ bit] & T[bit.bit_length()-1])
    alternatives = {(i,j):set() for i,t in enumerate(T) for j in bits(t)}
    for I,J,opts in patterns(n,b,L):
        z = union[I] & J
        if z & (z-1) or z & repeat[I]:
            continue
        if z:
            j = z.bit_length()-1
            i = (I & Tt[j]).bit_length()-1
            dest = alternatives[i,j]
        else:
            dest = hits
        lx,ly = capX[J],capY[I]
        dest.update(mask for sx,sy,mask in opts if sx <= lx and sy <= ly)

    # Every rectangle with |U|+|W|=n-k+1 must contain an edge.
    # Every heavy edge must be the ONLY edge in one such rectangle.
    # All other edges are already critical by their low endpoint.
    if 0 in hits:
        return "unavoidable_empty_rectangle", None
    if any(not opts for opts in alternatives.values()):
        return "heavy_edge_without_possible_witness", None
    cnf.extend(ids(mask) for mask in sorted(hits))
    top = a*c+r*b
    for opts in alternatives.values():
        if 0 in opts:
            continue
        minimal = []
        for mask in sorted(opts,key=lambda x:(x.bit_count(),x)):
            if not any(z & mask == z for z in minimal):
                minimal.append(mask)
        if len(minimal) == 1:
            cnf.extend([[-v] for v in ids(minimal[0])])
            continue
        clause = []
        for mask in minimal:
            v = ids(mask)
            if len(v) == 1:
                clause.append(-v[0])
            else:
                top += 1
                clause.append(top)
                cnf.extend([[-top,-x] for x in v])
        cnf.append(clause)
    return "cnf",cnf

def direct_certificate(n, a, b, L, T, true):
    c,r = n-b,n-a
    rows = tuple(L[i] | sum(1 << (b+j) for j in range(c) if 1+i*c+j in true)
                 for i in range(a)) + tuple(
        (T[i] << b) | sum(1 << j for j in range(b) if 1+a*c+i*b+j in true)
        for i in range(r))
    costs = [[int(not ((rows[i] >> j & 1) and ((i<a) != (j<b)))))
              for j in range(n)] for i in range(n)]
    _,m = linear_sum_assignment(costs)
    m = tuple(map(int,m))
    assert not sum(costs[i][j] for i,j in enumerate(m))
    out = tuple(sum(1 << v for v in range(n) if v != i and rows[i] >> m[v] & 1)
                for i in range(n))
    inc = transpose(out,n)
    deg = [(x.bit_count(),y.bit_count()) for x,y in zip(out,inc)]
    assert (k,k) not in deg
    full = (1 << n)-1
    checks = 0
    for s in range(full+1):
        if s.bit_count() >= k:
            continue
        live = full ^ s
        for adj in (out,inc):
            seen = live & -live
            while True:
                z = seen
                for i in bits(seen):
                    z |= adj[i] & live
                if z == seen:
                    break
                seen = z
            assert seen == live
        checks += 1
    cert = {}
    for u,N in enumerate(unions(out)):
        boundary = N & ~u
        if boundary.bit_count() == k:
            for j in bits(boundary):
                tail = inc[j] & u
                if tail.bit_count() == 1:
                    cert[tail.bit_length()-1,j] = (u,boundary ^ (1 << j))
    assert len(cert) == sum(x.bit_count() for x in out)
    for (i,j),(u,s) in cert.items():
        assert s.bit_count() == k-1 and not (s&u) and not ((u|s) >> j & 1)
        assert [(x,y) for x in bits(u) for y in bits(out[x] & ~(u|s))] == [(i,j)]
    print("ZERO",dict(n=n,k=k,B=rows,M=m,out=out,degrees_out_in=deg,
          deletion_sets=checks,arc_certificates_i_j_U_S=[
              (i,j,u,s) for (i,j),(u,s) in sorted(cert.items())]),flush=True)

# Nonvacuity control: the verified order-nine terminal graph from turn 2
# must satisfy all expansion and heavy-witness clauses at its actual edges.
H = (209,283,197,302,316,225,232,195,278)
n = len(H)
ct = transpose(H,n)
lo = [i for i in range(n) if H[i].bit_count() == 4]
hi = [i for i in range(n) if i not in lo]
li = [j for j in range(n) if ct[j].bit_count() == 4]
hj = [j for j in range(n) if j not in li]
def restrict(i, js):
    return sum(1 << h for h,j in enumerate(js) if H[i] >> j & 1)
L = tuple(restrict(i,li) for i in lo)
T = tuple(restrict(i,hj) for i in hi)
status,cnf = formula(n,len(li),L,T,False)
assert status == "cnf"
mixed = [bool(H[i] >> j & 1) for i in lo for j in hj] + [
         bool(H[i] >> j & 1) for i in hi for j in li]
with Minisat22(bootstrap_with=cnf) as s:
    assert s.solve(assumptions=[i if v else -i for i,v in enumerate(mixed,1)])
print("positive_rectangle_control",True,flush=True)

n = 10
ss = shapes(n)
print("necessary_shapes_a_b_p_q_h",ss,flush=True)
assert ss == [(4,6,0,3,9),(5,5,0,3,8),(5,5,0,3,9),(5,5,0,4,9)]
counts = Counter()
pending = []
for a,b,p,q,h in ss:
    # For p=0, expansion on every low-left subset gives
    # |N_LL(X)| >= |X|-(a-k). Hall defect implies a k-matching in LL.
    # Fix three edges on the diagonal. The optional fourth has four orbits.
    extras = [None] if q == 3 else [(0,1),(0,3),(3,0),(3,3)]
    for extra in extras:
        L = [1 << i if i < 3 else 0 for i in range(a)]
        if extra is not None:
            L[extra[0]] |= 1 << extra[1]
        L = tuple(L)
        hist = Counter()
        sk = skeletons(n-a,n-b,h)
        for T in sk:
            if monotonic()-start > 248:
                hist["not_started"] += 1
                continue
            status,cnf = formula(n,b,L,T,True)
            if cnf is None:
                hist[status] += 1
                continue
            with Minisat22(bootstrap_with=cnf) as solver:
                solver.conf_budget(8000)
                sat = solver.solve_limited()
                if sat:
                    direct_certificate(n,a,b,L,T,set(solver.get_model()))
                    raise SystemExit
                if sat is None:
                    pending.append((a,b,L,T))
                    hist["first_budget_unresolved"] += 1
                else:
                    hist["SAT_proved_impossible"] += 1
        assert sum(hist.values()) == len(sk)
        counts.update(hist)
        print("TEMPLATES", (a,b,q,h,extra), "colored_forests",len(sk),
              "outcomes",dict(hist),flush=True)

recovered = 0
for a,b,L,T in pending:
    if monotonic()-start > 260:
        break
    _,cnf = formula(n,b,L,T,True)
    with Minisat22(bootstrap_with=cnf) as solver:
        solver.conf_budget(60000)
        sat = solver.solve_limited()
        if sat:
            direct_certificate(n,a,b,L,T,set(solver.get_model()))
            raise SystemExit
        recovered += sat is False
unresolved = counts["not_started"] + len(pending)-recovered
print("ORDER_10",dict(skeleton_templates=sum(counts.values()),first_pass=dict(counts),
      retry_proved_impossible=recovered,unresolved=unresolved,
      exhaustive_nonexistence=(unresolved==0)),flush=True)
```
