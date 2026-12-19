```python
from itertools import combinations
from math import gcd, comb
from sympy import primerange, factorint, primitive_root

def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z-c*y, c*x-a*z, a*y-b*x

def canon(v, p):
    w = tuple(x % p for x in v)
    s = pow(next(x for x in w if x), -1, p)
    return tuple(s*x % p for x in w)

def certificate(p, V, H):
    A = [(0, 0, 0)] + [tuple(s*x % p for x in v) for v in V for s in H]
    assert len(set(A)) == len(A) == p
    det = sum(a*b for a, b in zip(cross(V[0], V[1]), V[2])) % p
    assert det
    D = {canon(tuple(x-y for x, y in zip(u, v)), p) for u, v in combinations(A, 2)}
    if len(D) <= p:
        print("COUNTEREXAMPLE", p, "points", sorted(A), "det", det,
              "normalized directions", sorted(D), flush=True)
        raise SystemExit
    return D

def conic_count(p, V, h):
    k = len(V)
    lines = {(i,j): cross(V[i], V[j]) for i,j in combinations(range(k), 2)}
    minors = {e: next((a,b) for a,b in combinations(range(3), 2)
                      if (V[e[0]][a]*V[e[1]][b]-V[e[0]][b]*V[e[1]][a]) % p)
              for e in lines}
    def active(e, q):
        u, v = V[e[0]], V[e[1]]
        a, b = minors[e]
        # These are the two chord coefficients times the same nonzero minor.
        A = (q[a]*v[b]-q[b]*v[a]) % p
        B = (u[a]*q[b]-u[b]*q[a]) % p
        return bool(A and B and pow(A,h,p) == pow(-B,h,p))
    hits = {}
    for i,j,m,n in combinations(range(k), 4):
        for e,f in [((i,j),(m,n)), ((i,m),(j,n)), ((i,n),(j,m))]:
            q = cross(lines[e], lines[f])
            if active(e,q) and active(f,q):
                hits.setdefault(canon(q,p), set()).update((e,f))
    correction = sum(len(edges)-1 for edges in hits.values())
    return k+h*comb(k,2)-correction, correction

def field_tables(p, g):
    # Find a primitive cubic x^3 = a + b*x + c*x^2.
    M = p**3-1
    N = p*p+p+1
    primes = tuple(factorint(M))
    a = g
    for c in range(p):
        for b in range(p):
            if any((x**3-c*x*x-b*x-a) % p == 0 for x in range(p)):
                continue
            def mul(u,v):
                i,j,k = u
                x,y,z = v
                t = j*z+k*y+c*k*z
                return ((i*x+a*t) % p, (i*y+j*x+a*k*z+b*t) % p,
                        (i*z+j*y+k*x+b*k*z+c*t) % p)
            def xp(n):
                u, v = (1,0,0), (0,1,0)
                while n:
                    if n & 1:
                        u = mul(u,v)
                    v = mul(v,v)
                    n //= 2
                return u
            if all(xp(M//q) != (1,0,0) for q in primes):
                values = []
                x,y,z = 1,0,0
                for _ in range(M):
                    values.append((x,y,z))
                    x,y,z = a*z % p, (x+b*z) % p, (y+c*z) % p
                logs = {v:i for i,v in enumerate(values)}
                assert len(logs) == M and (x,y,z) == (1,0,0)
                zech = [-1] + [logs[((1-x)%p,-y%p,-z%p)] % N
                               for x,y,z in values[1:]]
                return (a,b,c), values, logs, zech
    raise AssertionError("no primitive cubic found")

def progression_roots(d, k, h, M, N, zech, mask):
    # Bit j denotes the linear LCM factor T - gamma^((p-1)*j).
    # Chords from ray 0 to ray m factor via 1 - s*gamma^(m*d), s in H.
    roots = from_zero = 1
    r = d % N
    step = M//h
    for m in range(1,k):
        e = m*d % M
        for _ in range(h):
            j = zech[e]
            assert j >= 0
            from_zero |= 1 << j
            e = (e+step) % M
        roots = from_zero | ((roots << r) & mask) | (roots >> (N-r))
    return roots

for p in map(int, primerange(5, 62)):
    g = int(primitive_root(p))
    M, N = p**3-1, p*p+p+1
    poly, values, logs, zech = field_tables(p,g)
    mask = (1 << N)-1
    rows, conics = [], []
    for k in range(3,p):
        if (p-1) % k:
            continue
        h = (p-1)//k
        H = [pow(g,k*i,p) for i in range(h)]
        if k <= 10:
            counts = []
            for curved in (0,1):
                V = []
                for t in range(k):
                    if curved:
                        # Field reduction of norm-one elements x+y*sqrt(g).
                        den = pow((1-g*t*t) % p,-1,p)
                        v = (1,(1+g*t*t)*den % p,2*t*den % p)
                    else:
                        v = (1,t,t*t % p)
                    V.append(v)
                for scaled in (0,1):
                    W = [tuple(x*pow(g,scaled*i,p) % p for x in v)
                         for i,v in enumerate(V)]
                    n, corr = conic_count(p,W,h)
                    assert n == len(certificate(p,W,H))
                    counts.append((n,corr))
            conics.append((k,counts))
        step = M//h
        best, best_d, reps = N+1, None, 0
        for d in range(1,step):
            if N//gcd(N,d) < k:
                continue
            # H-scaling of alpha changes no slice; Frobenius and reversing
            # the progression preserve the number of F_p-directions.
            if d != min(d,p*d % step,p*p*d % step,(-d) % step,
                        (-p*d) % step,(-p*p*d) % step):
                continue
            roots = progression_roots(d,k,h,M,N,zech,mask)
            n = roots.bit_count()
            reps += 1
            if n < best:
                best, best_d = n, d
                if n <= p:
                    certificate(p,[values[i*d % M] for i in range(k)],H)
                    raise AssertionError("LCM and direct counts disagree")
        V = [values[i*best_d % M] for i in range(k)]
        D = certificate(p,V,H)
        exact_mask = sum(1 << (logs[v] % N) for v in D)
        assert exact_mask == progression_roots(best_d,k,h,M,N,zech,mask)
        rows.append((k,reps,best,best_d))
    print("p",p,"cubic RHS",poly,"progression (k,orbits,min,d)",rows,
          "conic (k,[(directions,correction) split,scaled,norm1,scaled])",conics,
          flush=True)
```
