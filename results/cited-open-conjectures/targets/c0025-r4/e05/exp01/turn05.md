```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, gcd, lcm
from time import monotonic

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

def audit(name, gens, N):
    start = monotonic()
    n = len(gens[0])
    identity = bytes(range(n))
    substitutions = [bytes.maketrans(identity, g) for g in gens]
    els, idx = [identity], {identity: 0}
    for a in els:
        for t in substitutions:
            b = a.translate(t)
            if b not in idx:
                assert len(els) < N, (name, "generated order exceeds", N)
                idx[b] = len(els)
                els.append(b)
    assert len(els) == N
    P = np.frombuffer(b"".join(els), np.uint8).reshape(N, n)
    dt = np.int32
    allg = np.arange(N, dtype=dt)
    inv = np.array([idx[row.tobytes()] for row in np.argsort(P, axis=1).astype(np.uint8)], dtype=dt)
    sgens = [idx[g] for g in gens]
    del els, idx

    base, levels = [], [allg]
    while len(levels[-1]) > 1:
        current = P[levels[-1]]
        b = int(np.argmin(np.sum(current == np.arange(n), axis=0)))
        base.append(b)
        levels.append(levels[-1][current[:, b] == b])
    images = P[:, base]
    f = n**np.arange(len(base), dtype=np.int64)
    assert n**len(base) < 2**63
    keys = images @ f
    assert len(np.unique(keys)) == N
    if n**len(base) <= 16_000_000:
        dense = np.full(n**len(base), -1, dtype=dt)
        dense[keys] = allg
        def lookup(img):
            return dense[img @ f]
    else:
        ordering = np.argsort(keys)
        sk = keys[ordering]
        def lookup(img):
            k = img @ f
            j = np.searchsorted(sk, k)
            assert np.array_equal(sk[j], k)
            return ordering[j].astype(dt)

    # Factor every right multiplier along the point stabilizer chain.
    tables = []
    rem = allg
    i = 0
    while i < len(base):
        j = i + 1
        while j < len(base) and len(levels[i]) // len(levels[j+1]) <= 96:
            j += 1
        code = images[:, i:j] @ f[:j-i]
        vals, first = np.unique(code[levels[i]], return_index=True)
        ts = levels[i][first]
        digits = np.searchsorted(vals, code[rem]).astype(dt)
        assert np.array_equal(vals[digits], code[rem])
        rem = lookup(P[inv[ts[digits], None], images[rem]])
        assert np.all(rem >= 0)
        tab = np.empty((len(ts), N), dtype=dt)
        for k, t in enumerate(ts):
            tab[k] = lookup(P[t, images])
        assert np.min(tab) >= 0
        tables.append((tab, digits))
        i = j
    assert not np.any(rem)
    tables.reverse()
    def mul(a, b):
        for tab, dig in tables:
            a = tab[dig[b], a]
        return a
    assert not np.any(mul(allg, inv))
    conjs = [mul(mul(s, allg), inv[s]) for s in sgens]

    reps, generators, lengths, owner, extended = [], [], [], {}, []
    def register(H, gs):
        key = H.tobytes()
        if key in owner:
            return owner[key]
        i = len(reps)
        owner[key] = i
        orbit = [H]
        for K in orbit:
            for conj in conjs:
                L = np.sort(conj[K])
                key = L.tobytes()
                if key not in owner:
                    owner[key] = i
                    orbit.append(L)
                else:
                    assert owner[key] == i
        reps.append(H)
        generators.append(gs)
        lengths.append(len(orbit))
        extended.append(False)
        return i

    cls = np.full(N, -1, dtype=dt)
    clsv = memoryview(cls)
    for x in range(N):
        if clsv[x] >= 0:
            continue
        powers, v = [0], x
        while v:
            powers.append(v)
            v = mul(v, x)
        d = len(powers)
        c = register(np.array(sorted(powers), dtype=dt), (x,) if x else ())
        front = np.array([a for k,a in enumerate(powers) if gcd(k,d) == 1], dtype=dt)
        cls[front] = c
        while len(front):
            z = np.unique(np.concatenate([conj[front] for conj in conjs]))
            assert np.all((cls[z] == -1) | (cls[z] == c))
            front = z[cls[z] == -1]
            cls[front] = c
    cyclic = range(len(reps))
    orders = np.array([len(H) for H in reps], dtype=dt)[cls]
    weights = []
    for c, observed in enumerate(np.bincount(cls)):
        d = len(reps[c])
        diag, r = divmod(N, d*lengths[c])
        assert r == 0
        phi = sum(gcd(k,d) == 1 for k in range(d))
        w, r = divmod(N*phi, d*diag)
        assert r == 0 and w == observed
        weights.append(w)
    assert sum(weights) == N

    k = 2
    while (factorial(k)//2) % N:
        k += 1
    allowed = [h for h in range(1, N//k+1) if N % h == 0]
    extended[0] = True
    for i, H in enumerate(reps):
        h, gs = len(H), generators[i]
        caps = [a for a in allowed if a > h and a % h == 0]
        if h == 1 or not caps:
            continue

        # Label H*x, then label the orbits of right H on those cosets:
        # they are precisely the double cosets H*x*H.
        cos = np.full(N, -1, dtype=dt)
        cv = memoryview(cos)
        rr = []
        for x in range(N):
            if cv[x] == -1:
                cos[mul(H, x)] = len(rr)
                rr.append(x)
        rr = np.array(rr, dtype=dt)
        nc = len(rr)
        assert nc*h == N
        ci = np.arange(nc, dtype=dt)
        to = np.concatenate([cos[mul(rr,s)] for s in gs])
        graph = coo_matrix((np.ones(len(to), np.bool_), (np.tile(ci,len(gs)), to)),
                           shape=(nc,nc)).tocsr()
        nd, dc = connected_components(graph, directed=False)
        sizes = np.bincount(dc, minlength=nd)
        chunks = np.split(np.argsort(dc), np.cumsum(sizes)[:-1])
        drep = np.array([rr[z[0]] for z in chunks], dtype=dt)
        dcg = dc[cos]
        d0 = dcg[0]
        normalreps = drep[sizes == 1]
        assert len(normalreps)*h*lengths[i] == N
        done = np.zeros(nd, dtype=bool)
        done[d0] = True
        sample = H[::max(1,h//16)]
        for j, x in enumerate(drep):
            if done[j]:
                continue
            y = mul(mul(normalreps,x),inv[normalreps])
            done[dcg[y]] = done[dcg[inv[y]]] = True
            divisor = lcm(h, int(orders[x]), *map(int,np.unique(orders[mul(sample,x)])))
            cap = max((a//h for a in caps if a % divisor == 0), default=0)

            # <H,x> is a union of double cosets. Saturate by H for free;
            # only right multiplication by x can add another double coset.
            count = 1 + int(sizes[j])
            if count > cap:
                continue
            seen = np.zeros(nd, dtype=bool)
            seen[d0] = seen[j] = True
            front = chunks[j]
            while count <= cap:
                nxt = np.unique(dcg[mul(rr[front],x)])
                nxt = nxt[~seen[nxt]]
                if not len(nxt):
                    break
                seen[nxt] = True
                count += int(sizes[nxt].sum())
                if count <= cap:
                    front = np.concatenate([chunks[t] for t in nxt])
            if count <= cap:
                K = allg[seen[dcg]]
                assert len(K) == count*h and len(K) in caps
                register(K, gs+(int(x),))
                extended[i] = True

    rows = []
    for i, H in enumerate(reps):
        if extended[i]:
            continue
        h = len(H)
        assert lengths[i]*h == N
        local = np.bincount(cls[H], minlength=len(cyclic))
        marks = []
        for c in cyclic:
            m, r = divmod((N//h)*int(local[c]), weights[c])
            assert r == 0
            marks.append(m)
        assert sum(m*w for m,w in zip(marks,weights)) == N
        omitted = tuple((c,len(reps[c]),weights[c]) for c in cyclic if marks[c] == 0)
        D = sum(w for _,_,w in omitted)
        rows.append((N//h, D, Fraction(D,N), omitted, i))
    best = min(r[2] for r in rows)
    print(name, "|G| =", N, "unrestricted mass =", sum(weights),
          "cyclic classes =", len(cyclic), "all subgroup classes =", len(reps)+1,
          "maximal classes =", len(rows), flush=True)
    print(" (index, D, delta), multiplicities:",
          sorted(Counter((a,b,str(c)) for a,b,c,_,_ in rows).items()))
    print(" minimum gap:", best-Fraction(89,325))
    for a,D,delta,omitted,i in rows:
        if delta == best or 325*D <= 89*N:
            print(" index", a, "signed margin", 325*D-89*N,
                  "omitted (class,order,mass)", omitted)
            if 325*D <= 89*N:
                print(" stabilizer generators (zero-based images):",
                      [P[s].tolist() for s in generators[i]])
    print(" seconds:", round(monotonic()-start,1), flush=True)

def perm(n,*cycles):
    p = list(range(n))
    for cyc in cycles:
        for a,b in zip(cyc,cyc[1:]+cyc[:1]):
            p[a-1] = b-1
    return bytes(p)

audit("M12", [perm(12,tuple(range(1,12))), perm(12,(3,7,11,8),(4,10,5,6)),
              perm(12,(1,12),(2,11),(3,6),(4,8),(5,9),(7,10))], 95040)

def unitary(q):
    if q == 4:
        def add(a,b): return a^b
        def neg(a): return a
        def times(a,b):
            r = 0
            while b:
                if b&1: r ^= a
                a = (a<<1) ^ (19 if a&8 else 0)
                b >>= 1
            return r
        prime_basis = [1,2,4,8]
    else:
        assert q == 5
        def add(a,b): return (a%5+b%5)%5 + 5*((a//5+b//5)%5)
        def neg(a): return (-a)%5 + 5*((-(a//5))%5)
        def times(a,b):
            x,y,z,w = a%5,a//5,b%5,b//5
            return (x*z+2*y*w)%5 + 5*((x*w+y*z)%5)
        prime_basis = [1,5]
    F = range(q*q)
    def power(x,e):
        r = 1
        for _ in range(e):
            r = times(r,x)
        return r
    bar = [power(x,q) for x in F]
    norm = [times(x,bar[x]) for x in F]
    recip = [power(x,q*q-2) for x in F]
    pts = []
    for z in product(F,repeat=3):
        if next((a for a in z if a),0) != 1:
            continue
        x,y,w = z
        if not add(add(times(bar[x],w),times(bar[w],x)),norm[y]):
            pts.append(z)
    assert len(pts) == q**3+1
    loc = {v:i for i,v in enumerate(pts)}
    def make(action):
        v = []
        for pt in pts:
            w = action(*pt)
            a = recip[next(b for b in w if b)]
            v.append(loc[tuple(times(a,b) for b in w)])
        assert len(set(v)) == len(pts)
        return bytes(v)
    def tr(a,b):
        return make(lambda x,y,z:(add(add(x,neg(times(bar[a],y))),times(b,z)),
                                  add(y,times(a,z)),z))
    gs = []
    for a in prime_basis:
        b = next(b for b in F if add(b,bar[b]) == neg(norm[a]))
        gs.append(tr(a,b))
    gs.extend(tr(0,b) for b in F if b and not add(b,bar[b]))
    gs.append(make(lambda x,y,z:(z,neg(y),x)))
    audit(f"PSU3({q})", gs, q**3*(q**3+1)*(q*q-1)//gcd(3,q+1))

unitary(4)
unitary(5)
audit("A9", [perm(9,tuple(range(1,10))), perm(9,(1,2,3))], 181440)
```
