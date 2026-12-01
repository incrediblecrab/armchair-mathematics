```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, gcd, isfinite, sqrt
import numpy as np
import sympy as sp

x = sp.Symbol("x")
ZERO = (0, 0, 1)
CLASSES = {1: "zero", 2: "square", 4: "nonsquare"}

def geometry(q, N):
    # Type (n,b,e): dimension, radical dimension, quadratic character of det(Q/rad).
    eta = 1 if q % 4 == 1 else -1
    I = [(q**j - 1)//(q-1) for j in range(N+1)]
    types = [(n,b,e) for n in range(N+1) for b in range(n+1)
             for e in ((1,) if n == b else (1,-1))]
    points, covers, down = {}, {}, {}
    for T in types:
        n,b,e = T
        k = n-b
        if not k:
            iso, plus, minus = 0, 0, 0
        elif k % 2:
            a = e * eta**(k//2) * q**(k//2)
            iso = I[k-1]
            plus, minus = (q**(k-1)+a)//2, (q**(k-1)-a)//2
        else:
            a = e * eta**(k//2) * q**(k//2-1)
            iso = I[k-1] + a
            plus = minus = (q**(k-1)-a)//2
        points[T] = (I[b]+q**b*iso, q**b*plus, q**b*minus)
        assert sum(points[T]) == I[n]
        C = {}
        for U,c in [((n-1,b-1,e), I[b]*q**k),
                    ((n-1,b+1,e*eta), iso),
                    ((n-1,b,e), plus),
                    ((n-1,b,-e), minus)]:
            if c:
                assert U in down
                C[U] = C.get(U,0)+c
        assert sum(C.values()) == I[n]
        covers[T] = C
        row = defaultdict(int)
        for U,c in C.items():
            for V,v in down[U].items():
                row[V] += c*v
        for V,v in row.items():
            row[V], rem = divmod(v, I[n-V[0]])
            assert rem == 0
        row[T] = 1
        assert row[ZERO] == 1
        down[T] = dict(row)
    return types, points, covers, down

def lift(g, R):
    h = [0]*(R+1)
    for i,c in enumerate(g):
        for j in range(R-2*i+1):
            h[i+j] += c*comb(R-2*i,j)
    return h

def sturm_data(h):
    p = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    f = p.sqf_part()
    chain = [f, f.diff()]
    while not chain[-1].is_zero:
        a,b = chain[-2:]
        rem = a.prem(b)
        if rem.is_zero:
            break
        if b.LC() < 0 and (a.degree()-b.degree()+1) % 2:
            rem = -rem
        chain.append((-rem).primitive()[1])
    def variations(at):
        s = []
        for a in chain:
            if a.is_zero:
                continue
            v = a.eval(0) if at == 0 else a.LC() * (at**a.degree())
            if v:
                s.append(1 if v > 0 else -1)
        return sum(a != b for a,b in zip(s,s[1:]))
    return (p.degree(), f.degree(), tuple(variations(t) for t in (-1,0,1)))

def defining_kernel(T, r, down, span, want_flags=False):
    types = sorted(U for U in down[T] if U[0] < r and span[U] == U[0])
    ix = {U:i for i,U in enumerate(types)}
    ranks = [U[0] for U in types]+[r]
    rows = [{ix[V]:a for V,a in down[U].items() if V in ix} for U in types]
    top = len(types)
    rows.append({**{ix[V]:a for V,a in down[T].items() if V in ix}, top:1})
    mob, H = [], []
    for t,row in enumerate(rows):
        rt = ranks[t]
        m = Counter({t:1})
        for w,a in row.items():
            if w != t:
                for s,v in mob[w].items():
                    m[s] -= a*v
        mob.append({s:v for s,v in m.items() if v})
        if not rt:
            H.append([1])
            continue
        K = {s:[0]*(rt-ranks[s]+1) for s in row if s != t}
        for w,a in row.items():
            for s,v in mob[w].items():
                if s != t:
                    K[s][ranks[w]-ranks[s]] += a*v
        h = [0]*rt
        for s,p in K.items():
            assert sum(p) == 0
            sign = (-1)**(rt-ranks[s])
            v = 0
            for i,c in enumerate(p[:-1]):
                v -= sign*c  # coefficient i after division by x-1
                for j,u in enumerate(H[s]):
                    h[i+j] += v*u
        H.append(h)
    flags = None
    if want_flags:
        @lru_cache(None)
        def f(t, mask):
            if not mask:
                return 1
            j = mask.bit_length()
            return sum(c*f(s,mask ^ (1 << (j-1))) for s,c in rows[t].items()
                       if ranks[s] == j)
        flags = [f(top,m) for m in range(1 << (r-1))]
    return H[-1], flags

def sign_at_minus(g, a, b):
    v, den = g[-1], 1
    for c in reversed(g[:-1]):
        den *= b
        v = den*c-a*v
    return (v > 0)-(v < 0)

def separates(g, cuts):
    return all(sign_at_minus(g,a,b) == (-1)**i
               for i,(a,b) in enumerate(cuts,1))

def root_test(g, cache, r):
    d = len(g)-1
    assert g[0] > 0 and g[-1] > 0
    key = (r,d)
    if key in cache and separates(g,cache[key]):
        return "cached"
    # Floating point only proposes rational cuts. Acceptance uses integer signs.
    scale = max(g)
    roots = np.roots([c/scale for c in reversed(g)])
    if all(isfinite(z.real) and abs(z.imag) < 1e-7*abs(z.real) and z.real < 0
           for z in roots):
        ts = sorted(-float(z.real) for z in roots)
        cuts = []
        for lo,hi in zip(ts,ts[1:]):
            mid = sqrt(lo*hi)
            for k in range(80):
                b = 1 << k
                a = round(mid*b)
                if lo < a/b < hi:
                    v = gcd(a,b)
                    cuts.append((a//v,b//v))
                    break
            else:
                cuts.append(mid.as_integer_ratio())
        if len(cuts) == d-1 and separates(g,cuts):
            cache[key] = cuts
            return "new"
    deg,sq,(vm,v0,vp) = sturm_data(g)
    return "sturm" if vm-v0 == sq else "failure"

def experiment(q, N=24):
    types, points, covers, down = geometry(q,N)
    for mask in (2,1,3,4,5,6,7):
        retained = {T:sum(v for i,v in enumerate(p) if mask & (1 << i))
                    for T,p in points.items()}
        span, aug, cache = {}, {}, {}
        stats = Counter()
        rankcounts = Counter()
        for T in types:
            n,b,e = T
            equal = [U for U in covers[T] if retained[U] == retained[T]]
            span[T] = span[equal[0]] if equal else n
            assert all(span[U] == span[T] for U in equal)
            if n == 0:
                aug[T] = [1]
                continue
            cap = min(24,span[T])
            S = [[0]*(j//2+1) for j in range(cap)]
            for U,a in down[T].items():
                j = U[0]
                if j < cap and U in aug:
                    for i,c in enumerate(aug[U]):
                        S[j][i] += a*c
            # Propositions 4.6-4.7: in the gamma basis, [h+1]_x has
            # coefficients B_h=B_{h-1}-z B_{h-2}. S_j sums augmented
            # gamma polynomials of j-flats. Thus T_{j+1}=S_j-T_j-zT_{j-1}.
            prev, cur = [], []
            for j,tot in enumerate(S):
                nxt = tot[:]
                for i,c in enumerate(cur):
                    nxt[i] -= c
                for i,c in enumerate(prev):
                    nxt[i+1] -= c
                prev,cur = cur,nxt
                r = j+1
                if r < 5:
                    continue
                g = cur[:]
                while len(g)>1 and not g[-1]:
                    g.pop()
                assert min(g) >= 0
                verdict = root_test(g,cache,r)
                stats[verdict] += 1
                rankcounts[r] += 1
                checkpoint = q == 3 and mask == 2 and T == (5,0,1) and r == 5
                if checkpoint or verdict == "failure":
                    h,flags = defining_kernel(T,r,down,span,checkpoint)
                    assert h == lift(g,r-1)
                    data = sturm_data(h)
                    print("KERNEL", dict(q=q, ambient=T, classes=mask, rank=r,
                          points=retained[T], gamma=g, H=h, flags=flags,
                          sturm_degree_sqdegree_variations=data), flush=True)
                    if checkpoint:
                        beta = flags[:]
                        for i in range(r-1):
                            for m in range(len(beta)):
                                if (m >> i) & 1:
                                    beta[m] -= beta[m ^ (1 << i)]
                        gf = [0]*len(g)
                        for s in range(1 << (r-2)):
                            if not s & (s << 1):
                                gf[s.bit_count()] += beta[(len(beta)-1) ^ s]
                        assert gf == g
                    if verdict == "failure":
                        nonsquare = next((a for a in range(2,q) if pow(a,(q-1)//2,q)==q-1),None)
                        diagonal = [1]*(n-b)
                        if e == -1:
                            diagonal[-1] = nonsquare
                        print("DIAGONAL", diagonal+[0]*b, "classes",
                              [v for k,v in CLASSES.items() if k & mask], flush=True)
                        raise SystemExit
            if cap == n:
                a = cur[:] + [0]*(n//2+1-len(cur))
                for i,c in enumerate(prev):
                    a[i+1] += c
                aug[T] = a
        print("PASS", q, mask, "tests", sum(stats.values()), "by method", dict(stats),
              "rank24", rankcounts[24], flush=True)

for q in (3,5,7):
    experiment(q)
```
