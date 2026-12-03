```python
from itertools import product, combinations
from collections import Counter
import sympy as sp

x = sp.symbols("x")
biggs = ((3,2,2,2,1,1,1), (1,1,1,1,1,1,3))
certificates = {}
totals = Counter()

def certificate(B, C):
    d, k = len(B), B[0]
    b, c = B + (0,), (0,) + C
    a = [k-b[j]-c[j] for j in range(d+1)]
    L = sp.diag(*a)
    for j in range(d):
        L[j,j+1], L[j+1,j] = b[j], c[j+1]
    P = sp.Poly(L.charpoly(x).as_expr(), x, domain=sp.QQ)
    eps = sp.Rational(1,1024)
    while True:
        roots = P.intervals(eps=eps)
        assert len(roots) == d+1 and all(m == 1 for _,m in roots)
        I = [ab for ab,_ in roots]
        if I[-3][1] < I[-2][0] and I[-2][1] < I[-1][0]:
            break
        eps /= 2
    lo = (I[-3][1]+I[-2][0])/2
    hi = (I[-2][1]+I[-1][0])/2

    def V(seq, z):
        s = [sp.sign(g.eval(z)) for g in seq]
        s = [t for t in s if t]
        return sum(t != u for t,u in zip(s,s[1:]))

    st = P.sturm()
    assert (V(st,lo)-V(st,k+1), V(st,hi)-V(st,k+1)) == (2,1)
    f, = [g for g,m in P.factor_list()[1] if g.eval(lo)*g.eval(hi) < 0]

    def red(v):
        return sp.Poly(v, x, domain=sp.QQ).rem(f).as_expr()

    def sign_at_root(v):
        if v == 0:
            return 0
        # Sturm-Tarski query at the sole root of f in (lo,hi).
        h = sp.Poly(v,x,domain=sp.QQ)
        seq = [f, (f.diff()*h).rem(f)]
        assert not seq[-1].is_zero
        while True:
            r = -seq[-2].rem(seq[-1])
            if r.is_zero:
                break
            seq.append(r)
        s = V(seq,lo)-V(seq,hi)
        assert s in (-1,1)
        return s

    u = [sp.Integer(1), red(x/k)]
    for j in range(1,d):
        u.append(red(((x-a[j])*u[j]-c[j]*u[j-1])/b[j]))
    assert red((x-a[d])*u[d]-c[d]*u[d-1]) == 0
    assert all(sign_at_root(red(1-z)) == 1 for z in u[1:])

    def comparison(i,e):
        m = red(i*i*(1-u[e])-e*e*(1-u[i]))
        return (m, sign_at_root(m))

    rows = [(i, comparison(i,d-1), comparison(i,d))
            for i in range(d//2+1,d-1)]
    return dict(charpoly=sp.factor(P.as_expr()), theta1_factor=f.as_expr(),
                theta1_interval=I[-2], sturm_cuts=(lo,hi), cosines=u,
                interior=rows, endpoint_M=comparison(d-1,d),
                witnesses=[i for i,v,w in rows if v[1]==w[1]==1])

def screen(adj):
    n = len(adj)
    dist = [-1]*n
    dist[0] = 0
    q = [0]
    for v in q:
        for w in adj[v]:
            if dist[w] == -1:
                dist[w] = dist[v]+1
                q.append(w)
    if len(q) != n:
        return "disconnected", None
    d = max(dist)
    if d < 5:
        return "small_d", None
    rows = [None]*(d+1)
    for j,nb in zip(dist,adj):
        r = [0,0,0]
        for w in nb:
            r[dist[w]-j+1] += 1
        if rows[j] is not None and rows[j] != r:
            return "non_DR_d>=5", None
        rows[j] = r
    return "DR_d>=5", (tuple(r[2] for r in rows[:-1]),
                        tuple(r[0] for r in rows[1:]))

def search(p):
    def neg(m):
        return tuple(-z % p for z in m)
    G = [m for m in product(range(p),repeat=4)
         if (m[0]*m[3]-m[1]*m[2]) % p == 1 and m < neg(m)]
    N = len(G)
    assert N == p*(p*p-1)//2
    idx = {s:i for i,m in enumerate(G) for s in (m,neg(m))}
    one = idx[1,0,0,1]
    t, T = idx[0,p-1,1,0], idx[1,1,0,1]

    def mul(i,j):
        a,b,c,d = G[i]
        e,f,g,h = G[j]
        return idx[(a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p]

    def inv(i):
        a,b,c,d = G[i]
        return idx[d,-b%p,-c%p,a]

    def generated(gens):
        q, seen = [one], {one}
        for v in q:
            for g in gens:
                w = mul(v,g)
                if w not in seen:
                    seen.add(w)
                    q.append(w)
        return frozenset(seen)

    assert len(generated((t,T))) == N
    conj = [[mul(mul(g,j),inv(g)) for j in range(N)] for g in (t,T)]
    order = []
    for j in range(N):
        v, n = j, 1
        while v != one:
            v, n = mul(v,j), n+1
        order.append(n)
    assert {mul(mul(g,t),inv(g)) for g in range(N)} == {
        j for j in range(N) if order[j] == 2}

    # Every A4, S4, A5 has a generating (2,3,m) pair for m=3,4,5.
    known = set()
    for s in range(N):
        if order[s] != 3:
            continue
        m = order[mul(t,s)]
        if m not in (3,4,5):
            continue
        H = generated((t,s))
        assert len(H) == {3:12,4:24,5:60}[m]
        if H in known:
            continue
        orbit = [H]
        known.add(H)
        for J in orbit:
            for perm in conj:
                K = frozenset(perm[j] for j in J)
                if K not in known:
                    known.add(K)
                    orbit.append(K)

        cid, reps = [-1]*N, []
        for g in [one]+list(range(N)):
            if cid[g] == -1:
                j = len(reps)
                reps.append(g)
                for h in H:
                    cid[mul(g,h)] = j
        assert len(reps)*len(H) == N
        covered, atoms = {0}, []
        for v,g in enumerate(reps):
            if v in covered:
                continue
            ig = inv(g)
            nb = {cid[mul(h,z)] for h in H for z in (g,ig)}
            assert not nb & covered
            covered.update(nb)
            if len(nb) <= 12:
                lifts = [reps[j] for j in sorted(nb)]
                adj = [tuple(cid[mul(y,z)] for z in lifts) for y in reps]
                atoms.append((g,len(nb),adj))
        assert len(covered) == len(reps)

        summary = Counter()
        for size in (1,2):
            for A in combinations(atoms,size):
                if sum(z[1] for z in A) > 12:
                    continue
                summary["single" if size==1 else "pair"] += 1
                adj = A[0][2] if size==1 else [
                    v+w for v,w in zip(A[0][2],A[1][2])]
                outcome, array = screen(adj)
                summary[outcome] += 1
                if array is not None:
                    if array not in certificates:
                        certificates[array] = certificate(*array)
                        print("CERT",array,certificates[array],flush=True)
                    print("HIT p,H_order,H_gens,D_reps,array:",
                          p,len(H),(G[t],G[s]),[G[z[0]] for z in A],array,flush=True)
        print("CLASS p,H_order,H_gens,class_length,index,counts:",
              p,len(H),(G[t],G[s]),len(orbit),len(reps),dict(summary),flush=True)
        totals.update(summary)
        totals["classes"] += 1

for p in (7,11,13,17,19,23):
    search(p)
assert biggs in certificates, "Biggs-Smith control missing"
print("TOTAL",dict(totals),"distinct_surviving_arrays",len(certificates))
print("COUNTEREXAMPLE_ARRAYS",[a for a,c in certificates.items() if c["witnesses"]])
```
