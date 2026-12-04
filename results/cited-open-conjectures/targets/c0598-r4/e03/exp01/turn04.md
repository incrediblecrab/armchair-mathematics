```python
from itertools import combinations, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic

# Independent local obstruction search. Assume a connected, two-cop-losing
# side board: a hub, an anticomplete hole, and any number of hub neighbors.
# Try to refute this assumption using at most three named hub neighbors.
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def pattern(a, q):
    return sum(((a[x] >> y) & 1) << j
               for j, (x, y) in enumerate(combinations(q, 2)))

bad1, bad2 = {}, {}
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    a = [0]*6
    for x, y in zip(p, p[1:]):
        a[x] |= 1 << y
        a[y] |= 1 << x
    bad1.setdefault(pattern(a, range(5)), set()).add(a[5] & 31)
    if a[4] >> 5 & 1:
        bad2.setdefault(pattern(a, range(4)), {}).setdefault(a[4] & 15, set()).add(a[5] & 15)

@lru_cache(None)
def projections(n, q):
    return tuple(sum(((s >> x) & 1) << j for j, x in enumerate(q))
                 for s in range(1 << n))

def search(t, seconds):
    end = monotonic() + seconds
    B = t+1
    H = ((1 << t)-1) << 1
    group = [tuple(sum(1 << ((r+d*j) % t) for j in bits(m))
                   for m in range(1 << t)) for r in range(t) for d in (-1, 1)]
    cuts = [set() for _ in range(4)]
    reps = {}
    calls = Counter()

    def orbit(key):
        hs, es = key
        k = len(hs)
        ix = {p: j for j, p in enumerate(combinations(range(k), 2))}
        O = set()
        for perm in permutations(range(k)):
            z = sum(((es >> ix[tuple(sorted(p))]) & 1) << j
                    for j, p in enumerate(combinations(perm, 2)))
            O.update((tuple(g[hs[i]] for i in perm), z) for g in group)
        return O

    def canon(key):
        if key not in reps:
            O = orbit(key)
            m = min(O)
            reps.update(dict.fromkeys(O, m))
        return reps[key]

    @lru_cache(None)
    def core(key):
        hs, es = key
        a = [0] * (B + len(hs))
        def link(x, y):
            a[x] |= 1 << y
            a[y] |= 1 << x
        for i in range(t):
            link(1+i, 1+(i+1)%t)
        for i, h in enumerate(hs):
            link(0, B+i)
            for j in bits(h):
                link(1+j, B+i)
        for j, (x,y) in enumerate(combinations(range(len(hs)), 2)):
            if es >> j & 1:
                link(B+x, B+y)
        return tuple(a)

    @lru_cache(None)
    def geometry(key):
        a = core(key)
        n = len(a)
        ms = list(range(1, 1 << n, 2))
        for q in combinations(range(n), 5):
            bad = bad1.get(pattern(a, q))
            if bad:
                tab = projections(n, q)
                ms = [m for m in ms if tab[m] not in bad]
        return tuple(ms)

    def cut(key):
        hs, es = key
        for k in range(1, len(hs)+1):
            if not cuts[k]:
                continue
            ix = {p:j for j,p in enumerate(combinations(range(len(hs)),2))}
            for I in combinations(range(len(hs)), k):
                z = sum(((es >> ix[p]) & 1) << j for j,p in enumerate(combinations(I,2)))
                if (tuple(hs[i] for i in I), z) in cuts[k]:
                    return True
        return False

    def extensions(key):
        hs, es = key
        a = core(key)
        k = len(hs)
        result = []
        for m in geometry(key):
            h = (m & H) >> 1
            if ((h,), 0) in cuts[1]:
                continue
            z = m >> B
            if any(((v,h), z >> i & 1) in cuts[2] for i,v in enumerate(hs)):
                continue
            if cuts[3] and any(((hs[i],hs[j],h),
                        int(bool(a[B+i] & (1 << (B+j)))) |
                        ((z >> i & 1) << 1) | ((z >> j & 1) << 2)) in cuts[3]
                        for i,j in combinations(range(k),2)):
                continue
            result.append(m)
        return result

    def child(key, m):
        hs, es = key
        a = core(key)
        k = len(hs)
        z = sum(((((m >> (B+i)) if j == k else (a[B+i] >> (B+j))) & 1) << p)
                for p,(i,j) in enumerate(combinations(range(k+1),2)))
        return canon((hs+((m & H) >> 1,), z))

    def test(key):
        hs, es = key
        a = core(key)
        n = len(a)
        ms = extensions(key)
        F = (1 << (n+len(ms))) - 1
        N = [v | (1 << i) for i,v in enumerate(a)]
        # R gives exact cop attacks from core vertices, and an
        # overapproximation of robber moves between exterior symbols.
        R = N[:] + [0]*len(ms)
        rows = [(1 << len(ms))-1 for _ in ms]
        for q in combinations(range(n),4):
            bad = bad2.get(pattern(a,q))
            if not bad:
                continue
            tab = projections(n,q)
            ps = [tab[m] for m in ms]
            S = [0]*16
            for j,p in enumerate(ps):
                S[p] |= 1 << j
            ban = [sum(S[z] for z in bad.get(p,())) for p in range(16)]
            for j,p in enumerate(ps):
                rows[j] &= ~ban[p]
        hh = [(m & H) >> 1 for m in ms]
        for j,m in enumerate(ms):
            for x in bits(m):
                R[x] |= 1 << (n+j)
            row = rows[j]
            for i in bits(row):
                if ((hh[j],hh[i]),1) in cuts[2] or (cuts[3] and any(
                    ((h,hh[j],hh[i]), ((m >> (B+s)) & 1) |
                       (((ms[i] >> (B+s)) & 1) << 1) | 4) in cuts[3]
                    for s,h in enumerate(hs))):
                    row ^= 1 << i
            R[n+j] = m | ((row | (1 << j)) << n)
        @lru_cache(1024)
        def reach(s):
            z = 0
            for i in bits(s):
                z |= R[i]
            return z

        def win(Q, attacks, moves):
            W = [Q & ~m for m in attacks]
            while all(W):
                E = [reach(s) for s in W]
                Z = []
                for s, dest in zip(W, moves):
                    for d in dest:
                        s &= E[d]
                        if not s:
                            break
                    Z.append(s)
                if Z == W:
                    return False
                W = Z
            return True

        # Start hub,x. Every safe start lies on the hole. Keep x still:
        # within a component outside N[x], the mobile cop can walk to
        # any prescribed actual core vertex before starting its strategy.
        singles = [list(bits(s)) for s in N]
        for x in range(n):
            safe = F & ~R[x]
            starts = H & safe
            while starts:
                Q = starts & -starts
                while True:
                    Z = safe & reach(Q)
                    if Z == Q:
                        break
                    Q = Z
                if not win(Q, R[:n], singles):
                    break
                starts &= ~Q
            else:
                return "stationary"
        cs = list(combinations_with_replacement(range(n),2))
        ids = {c:j for j,c in enumerate(cs)}
        moves = [sorted({ids[min(z,w),max(z,w)] for z in singles[x] for w in singles[y]})
                 for x,y in cs]
        if win(F,[R[x] | R[y] for x,y in cs],moves):
            return "mobile"
        return None

    for cap in (2,3):
        for rnd in range(1,50):
            delta = Counter()
            level = [((),0)]
            for k in range(cap+1):
                children = set()
                for key in sorted(level):
                    if monotonic() > end:
                        print("LIMIT C",t,"cap/round/level",cap,rnd,k,
                              "new cuts",dict(delta),"tests",dict(calls),flush=True)
                        return
                    if cut(key):
                        continue
                    reason = test(key)
                    calls[k] += 1
                    if reason:
                        if k == 0:
                            print("ROOT EXCLUDED C",t,"cap",cap,"round",rnd,
                                  "by",reason,"tests",dict(calls),flush=True)
                            return
                        cuts[k].update(orbit(key))
                        delta[k,reason] += 1
                    elif k < cap:
                        children.update(child(key,m) for m in extensions(key))
                level = children
            rootm = sorted({canon(child(((),0),m))[0][0] for m in extensions(((),0))})
            print("C",t,"cap",cap,"round",rnd,"new orbit cuts",dict(delta),
                  "surviving attachment reps",rootm,flush=True)
            if not delta:
                break
    print("STABLE C",t,"tests",dict(calls),flush=True)

search(4,28)
search(5,238)
```
