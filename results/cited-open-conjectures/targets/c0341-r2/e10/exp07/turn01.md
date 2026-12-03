```python
from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from pysat.solvers import Solver

def edge(u, v):
    return (u, v) if u < v else (v, u)

def seed(k, t):
    q = 2*k + 1
    n = q*(t+1) + 2
    faces = []
    for side in (0, 1):
        disk = [tuple(range(n))[::1 if side == 0 else -1]]
        for i in range(1, t+1):
            u = (side-i) % n
            v = (u+q*i+1) % n
            j, = [j for j, f in enumerate(disk) if u in f and v in f]
            f = disk.pop(j)
            a, b = sorted((f.index(u), f.index(v)))
            disk.extend((f[a:b+1], f[b:]+f[:a+1]))
        faces.extend(disk)
    assert all(len(f) == q+2 for f in faces)
    return n, faces

def incidence(F):
    D = defaultdict(list)
    for i, f in enumerate(F):
        for u, v in zip(f, f[1:]+f[:1]):
            D[edge(u,v)].append((i,u,v))
    assert all(len(z) == 2 and z[0][1:] == z[1][1:][::-1] for z in D.values())
    return D

def moves(F, D):
    out = []
    for old, ((i,u,v),(j,_,_)) in D.items():
        f, g = F[i], F[j]
        if len(set(f).intersection(g)) != 2:
            continue
        a, b = f.index(v), g.index(u)
        f, g = f[a:]+f[:a], g[b:]+g[:b]
        assert f[-1] == u and g[-1] == v
        rim = f+g[1:-1]
        h = len(f)-1
        assert len(set(rim)) == len(rim) == 2*h
        for a in range(h):
            p = rim[a:]+rim[:a]
            new = edge(p[0],p[h])
            if new not in D:
                out.append((i,j,old,new,p[:h+1],p[h:]+p[:1]))
    return out

def adj(n, E):
    A = [0]*n
    for u,v in E:
        assert 0 <= u < v < n
        A[u] |= 1 << v
        A[v] |= 1 << u
    return A

def walk(A, u, r):
    s = 1 << u
    for _ in range(r):
        z = 0
        while s:
            a = s & -s
            z |= A[a.bit_length()-1]
            s ^= a
        s = z
    return s

def admissible(A, added, k):
    # The previously valid graph can acquire a short odd cycle only through
    # an added edge. Its endpoints then have an even walk of length exactly 2k.
    return all(not (walk(A,u,k) & walk(A,v,k)) for u,v in added)

def hamiltonian(n, E):
    ids = {e:i for i,e in enumerate(sorted(E),1)}
    inc = [[] for _ in range(n)]
    for (u,v),i in ids.items():
        inc[u].append(i)
        inc[v].append(i)
    with Solver(name='g3') as S:
        for a in inc:
            if len(a) < 2:
                return False
            for j in range(len(a)):
                S.add_clause(a[:j]+a[j+1:])
            for tri in combinations(a,3):
                S.add_clause([-x for x in tri])
        while S.solve():
            model = {x for x in S.get_model() if x > 0}
            B = [[] for _ in range(n)]
            for (u,v),i in ids.items():
                if i in model:
                    B[u].append(v)
                    B[v].append(u)
            rem = set(range(n))
            while rem:
                comp = {rem.pop()}
                stack = list(comp)
                while stack:
                    for v in B[stack.pop()]:
                        if v in rem:
                            rem.remove(v)
                            comp.add(v)
                            stack.append(v)
                if len(comp) == n:
                    return True
                S.add_clause([i for (u,v),i in ids.items() if (u in comp) != (v in comp)])
    return False

def indpoly(A, order):
    # Evaluate the independence polynomial at 2^(n+1). Its coefficients
    # fit in separate base digits, so this enumerates sets by size exactly.
    n = len(A)
    future = [0]*(n+1)
    for j in range(n-1,-1,-1):
        future[j] = future[j+1] | A[order[j]]
    dp = {0:1}
    for j,v in enumerate(order):
        keep = future[j+1]
        bit = (1 << v) & keep
        nd = defaultdict(int)
        for mask,p in dp.items():
            z = mask & keep
            nd[z] += p
            if not (mask & A[v]):
                nd[z|bit] += p << (n+1)
        dp = nd
    return dp[0]

def experiment(k,t):
    n,F = seed(k,t)
    q,L,b = 2*k+1,2*k+3,k*(t+1)+1
    D = incidence(F)
    E = frozenset(D)
    A = adj(n,E)
    assert admissible(A,E,k) and len(E) == L*(t+1)
    H0 = {edge(v,(v+1)%n) for v in range(n)}
    order = [0]
    for i in range(1,t+1):
        order += [n-i] + list(range((q-1)*(i-1)+1,(q-1)*i+1))
    order += list(range((q-1)*t+1,n-t))
    assert sorted(order) == list(range(n))
    digitmask = (1 << (n+1))-1
    def coeff(P):
        return (P >> (b*(n+1))) & digitmask
    def alpha(P):
        return (P.bit_length()-1)//(n+1)
    baseP = indpoly(A,order)
    assert alpha(baseP) == b
    options = moves(F,D)
    rng = Random(10000*k+t)
    stats, hist, seen = defaultdict(Counter), defaultdict(Counter), defaultdict(set)
    best = {}
    delcache = {}
    def test(group, path, batch):
        if batch:
            old = frozenset(m[2] for m in path)
            new = frozenset(m[3] for m in path)
            if len(new) != len(path):
                return
            result = (E-old)|new
        else:
            result = E
            for m in path:
                assert m[2] in result and m[3] not in result
                result = (result-{m[2]})|{m[3]}
        if result in seen[group]:
            return
        seen[group].add(result)
        st = stats[group]
        B = adj(n,result)
        if not admissible(B,result-E,k):
            st['short_odd'] += 1
            return
        if H0 <= result or hamiltonian(n,result):
            st['ham'] += 1
            return
        P = indpoly(B,order)
        a,c = alpha(P),coeff(P)
        hist[group][a] += 1
        if batch:
            if old not in delcache:
                delcache[old] = coeff(indpoly(adj(n,E-old),order))
            assert 0 <= c <= delcache[old]
        witness = (a,c,tuple((m[2],m[3]) for m in path),
                   delcache[old] if batch else None)
        if group not in best or witness[:2] < best[group][:2]:
            best[group] = witness
        if a < b:
            finalfaces = F.copy()
            for i,j,_,_,f,g in path:
                finalfaces[i],finalfaces[j] = f,g
            assert frozenset(incidence(finalfaces)) == result
            print("CANDIDATE",k,t,witness,finalfaces,"packed polynomial",P,flush=True)
            raise SystemExit
    for m in options:
        test('single',[m],True)
    if (k,t) == (2,7):
        for a,bm in combinations(options,2):
            if a[0] not in bm[:2] and a[1] not in bm[:2]:
                test('all_disjoint_pairs',[a,bm],True)
    valid_one = [m for m in options if admissible(adj(n,(E-{m[2]})|{m[3]}),[m[3]],k)]
    for rep in range(96):
        pool = (options if rep%2 else valid_one).copy()
        rng.shuffle(pool)
        used,diags,path = set(),set(),[]
        for m in pool:
            if used.isdisjoint(m[:2]) and m[3] not in diags:
                used.update(m[:2])
                diags.add(m[3])
                path.append(m)
        if len(path) >= 2:
            test('disjoint_greedy',path,True)
    for rep in range(24):
        ff,ee,path,visited = F.copy(),E,[],{E}
        for step in range(10):
            pool = moves(ff,incidence(ff))
            rng.shuffle(pool)
            for m in pool:
                if path and set(path[-1][:2]).isdisjoint(m[:2]):
                    continue
                ne = (ee-{m[2]})|{m[3]}
                if ne in visited or not admissible(adj(n,ne),[m[3]],k):
                    continue
                i,j,_,_,f,g = m
                ff[i],ff[j] = f,g
                ee = ne
                visited.add(ee)
                path.append(m)
                break
            else:
                break
        if len(path) >= 2:
            assert frozenset(incidence(ff)) == ee
            test('overlap',path,False)
    print("A",k,t,"n,b,m,seed_bsets",n,b,len(E),coeff(baseP),flush=True)
    for group in seen:
        print(group, "distinct",len(seen[group]),dict(stats[group]),
              "nonham_alpha",dict(sorted(hist[group].items())),
              "min_(alpha,bsets)",best.get(group,())[:2],flush=True)
    if (k,t) == (2,7):
        print("representatives (alpha, surviving b-sets, flips, b-sets after deletions)",
              best,flush=True)

for k,t in [(2,7)]+[(3,t) for t in range(4,11)]:
    experiment(k,t)
```
