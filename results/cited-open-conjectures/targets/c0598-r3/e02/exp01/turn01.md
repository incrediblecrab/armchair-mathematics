```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def anchors(h):
    a = [0] * 5
    n = 0
    for i in range(5):
        for _ in range(1 + (i in (0, 1)[:h])):
            a[i] |= 1 << n
            a[(i + 2) % 5] |= 1 << n
            n += 1
    for i in range(5):
        while a[i].bit_count() < 3:
            a[i] |= 1 << n
            n += 1
    assert all((a[i] & a[j] == 0) == ((i-j) % 5 in (1,4))
               for i,j in combinations(range(5), 2))
    return a, n

def path6(adj, allowed):
    def extend(v, free, depth):
        nxt = free & adj[v]
        if depth == 5:
            return [next(bits(nxt))] if nxt else None
        rest = free & ~adj[v]
        for w in bits(nxt):
            z = extend(w, rest, depth+1)
            if z is not None:
                return [w] + z
    for v in bits(allowed):
        z = extend(v, allowed ^ (1 << v), 1)
        if z is not None:
            return [v] + z

def instance(h, low, high, seconds):
    A, d = anchors(h)
    ts = A + [sum(1 << x for x in s) for k in (3,2) if k == 3 or low
              for s in combinations(range(d), k)
              if sum(1 << x for x in s) not in A]
    m = len(ts)
    def graph(p):
        vs, ty, groups = [], [], []
        for i,t in enumerate(ts):
            first = len(vs)
            vs.extend([t] if t.bit_count()==3 else [t | (1 << (d+j)) for j in range(p)])
            ty.extend([i] * (len(vs)-first))
            groups.append(((1 << (len(vs)-first))-1) << first)
        nb = [sum(1 << j for j,y in enumerate(vs) if not x&y) for x in vs]
        return vs, ty, groups, nb
    L, lt, lg, la = graph(low)
    U, ut, ug, ua = graph(high) if low != high else (L,lt,lg,la)
    ground = [i for i,t in enumerate(ts) if t.bit_count() == 3]
    assert all(U[i] == ts[i] for i in ground)
    allu = (1 << len(U))-1
    base = (1 << 5)-1
    sat = Solver(name='g4', bootstrap_with=[[i+1] for i in range(5)])
    conflict = [0]*m
    cnt = Counter()
    @lru_cache(None)
    def pairpath(s,t,e):
        adj = [a & base for a in la[:5]] + [s | (e<<6),t | (e<<5)]
        for i in range(5):
            adj[i] |= ((s>>i)&1)<<5 | ((t>>i)&1)<<6
        return path6(adj,127)
    for i,j in combinations(range(5,m),2):
        vi = next(bits(lg[i]))
        for vj in list(bits(lg[j]))[:2]:
            w = pairpath(la[vi]&base,la[vj]&base,int(not L[vi]&L[vj]))
            if w:
                actual = [*range(5),vi,vj]
                p = [L[actual[q]] for q in w]
                assert all((not (p[a]&p[b])) == (b==a+1)
                           for a,b in combinations(range(6),2))
                conflict[i] |= 1<<j
                conflict[j] |= 1<<i
                sat.add_clause([-i-1,-j-1])
                cnt['binary_path'] += 1
                break

    def chordal(S):
        # LexBFS order reversed must be a perfect elimination order.
        cells, seen = [S], 0
        while cells:
            b = cells[0] & -cells[0]
            v = b.bit_length()-1
            prev = seen & ua[v]
            while prev:
                q = prev & -prev
                prev ^= q
                if prev & ~ua[q.bit_length()-1]:
                    return False
            seen |= b
            cells[0] ^= b
            new = []
            for B in cells:
                x = B & ua[v]
                if x: new.append(x)
                if B ^ x: new.append(B ^ x)
            cells = new
        return True

    def certify(S,centers):
        used = set()
        while S:
            front = S & -S
            comp = 0
            while front:
                comp |= front
                S &= ~front
                nxt = 0
                for v in bits(front):
                    nxt |= ua[v]
                front = nxt & S
            z = next((v for v in centers if not comp & ~(ua[v] | (1<<v))),None)
            if z is not None:
                used.add(z)
            elif not chordal(comp):
                return None
        return used

    def modelmask(gs,sel):
        out = 0
        for i in sel: out |= gs[i]
        return out

    start = monotonic()
    while monotonic()-start < seconds:
        if not sat.solve():
            sat.delete()
            return 'EXHAUSTED',dict(cnt)
        sel = [x-1 for x in sat.get_model() if x>0]
        cnt['models'] += 1
        mask = modelmask(lg,sel)
        w = path6(la,mask)
        if w:
            assert all((not L[w[i]]&L[w[j]]) == (j==i+1)
                       for i,j in combinations(range(6),2))
            support = set(lt[v] for v in w) - set(range(5))
            sat.add_clause([-i-1 for i in support])
            cnt['additional_path'] += 1
            continue
        centers = [i for i in sel if i in ground]
        live = modelmask(ug,sel)
        guards = []
        for a,b in combinations(centers,2):
            if ts[a]&ts[b]: continue
            R = allu & ~(ua[a]|ua[b]|1<<a|1<<b)
            R &= ~modelmask(ug,bits(conflict[a]|conflict[b]))
            guards.append(((R&live).bit_count(),R.bit_count(),a,b,R))
        learned = False
        for _,__,a,b,R in sorted(guards):
            S = R & live
            if certify(S,centers) is None: continue
            absent = [i for i in range(m) if ug[i]&R and not ug[i]&S]
            missing = []
            def grow(ids):
                nonlocal S
                if not ids: return
                bigger = S | modelmask(ug,ids)
                if certify(bigger,centers) is not None:
                    S = bigger
                elif len(ids)==1:
                    missing.append(ids[0])
                else:
                    t=len(ids)//2
                    grow(ids[:t])
                    grow(ids[t:])
            grow(absent)
            used = certify(S,centers)
            assert used is not None
            needed = ({a,b}|used)-set(range(5))
            sat.add_clause([-i-1 for i in sorted(needed)] + [i+1 for i in missing])
            cnt['guard_certificate'] += 1
            learned = True
            break
        if not learned:
            sat.delete()
            return 'UNRESOLVED_MODEL',dict(cnt),[ts[i] for i in sel]
    sat.delete()
    return 'TIME_SLICE',dict(cnt)

# A disjoint pair of ground guards forces every safe robber triple to
# have trace size >=2. Smaller traces, including the empty trace, are
# therefore unrestricted, not assumed absent. A chordal residual
# component is one-cop-win; alternatively the mobile cop can walk to
# a certified ground vertex dominating its component. Neither argument
# assumes cop number is monotone. Low-pool paths persist at larger
# pools; high-pool guard certificates restrict to smaller pools.
for h in (2,1,0):
    print("anchor",h,anchors(h),flush=True)
    for lo,hi in ((0,0),(1,1),(2,14)):
        print("range",lo,hi,instance(h,lo,hi,13),flush=True)
```
