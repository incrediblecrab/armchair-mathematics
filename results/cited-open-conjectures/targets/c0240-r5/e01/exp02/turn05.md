```python
from itertools import combinations, permutations
from collections import Counter
from functools import reduce
from operator import or_, and_
from random import Random
from time import monotonic

V = range(7)
L = [tuple((j-a) % 7 for a in (0,1,3)) for j in V]
pencils = [tuple(j for j in V if i in L[j]) for i in V]
layouts = {}
for p in permutations(V):
    rows = tuple(tuple(sorted(p[j] for j in row)) for row in pencils)
    layouts.setdefault(tuple(sorted(rows)), rows)
layouts = list(layouts.values())
assert len(layouts) == 30
allow = {(a,b,c): sum(1 << k for k,rows in enumerate(layouts) if (a,b,c) not in rows)
         for a,b,c in combinations(V,3)}

# Inverse search with an arbitrary common core C. Strip C from the maximal
# holes and discard redundant holes. The residual maximal holes form a clutter
# E on q points. If d=|C|+c, each pencil union U_i has size at most c.
# If |U_i|=c, C union U_i must be an ENTIRE translate of D.
def coordmask(s):
    return sum(1 << i for i in s)

def bits(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z ^= b

def enum(q, deadline):
    f = (1 << q)-1
    pc = [x.bit_count() for x in range(f+1)]
    down = [sum(1 << y for y in range(x+1) if y & x == y) for x in range(f+1)]
    stats = Counter()
    samples = {}
    control = None

    # c>=q cannot win. For c=q-1, pairwise unions miss a residual
    # coordinate, so at most one of each complementary pair is admitted.
    for c in range(2,q-1):
        cap = 1 << c
        # Six tight sets P+ab, for all pairs of four distinct coordinates,
        # cannot be translates, even with arbitrary common C. With a faithful
        # character write z=sum chi(C union P). The six |z+chi(a)+chi(b)|
        # must agree. Subtracting opposite-pair sums of their squares forces
        # opposite chords perpendicular for all three pairings. For distinct
        # unit points A,B,C',D', (A-B) perpendicular to (C'-D') implies
        # AB=-C'D'. Two such equations already force a coincidence.
        impossible = []
        for P in combinations(range(q),c-2):
            h = coordmask(P)
            for Q in combinations(list(bits(f ^ h)),4):
                impossible.append(frozenset(h | (1 << x) | (1 << y)
                                            for x,y in combinations(Q,2)))
        comp = [sum(1 << y for y in range(1,f+1)
                    if x & y not in (x,y) and pc[x | y] <= c) for x in range(f+1)]

        for a in range(max(1,c-2),c):
            root = (1 << a)-1
            orig = comp[root] & sum(1 << x for x in range(1,f+1) if pc[x] <= a)
            # Fix the largest generator and quotient only by its stabilizer.
            maps = []
            for A in permutations(range(a)):
                for B in permutations(range(a,q)):
                    p = A+B
                    maps.append([coordmask(p[i] for i in bits(x)) for x in range(f+1)])
            seen = set()

            def dfs(E,cand,live,support,common,admitted,code):
                nonlocal control
                stats["nodes"] += 1
                if stats["nodes"] % 16384 == 0 and monotonic() > deadline:
                    raise TimeoutError
                m = len(E)
                if support == f and not common and admitted.bit_count() > cap and code not in seen:
                    for remap in maps:
                        seen.add(sum(1 << remap[x] for x in E))
                    stats["rooted_winning_abstract_clutters"] += 1
                    Z = E+(0,)*(7-m)
                    unique = set()
                    for k in bits(live):
                        U = tuple(Z[i] | Z[j] | Z[h] for i,j,h in layouts[k])
                        key = tuple(sorted(set(U)))
                        if key in unique:
                            continue
                        unique.add(key)
                        assert max(map(int.bit_count,U)) <= c
                        tight = frozenset(x for x in U if pc[x] == c)
                        record = (q,c,E,k,U,admitted.bit_count())
                        stats["distinct_pencil_profiles_per_clutter"] += 1
                        if any(K <= tight for K in impossible):
                            stats["six_tight_pair_obstruction"] += 1
                            if control is None:
                                control = record
                        else:
                            stats["not_ruled_out"] += 1
                            if len(samples) < 400:
                                samples.setdefault((c,key),record)
                if m == 7 or admitted.bit_count() + min(7-m,cand.bit_count())*((1 << a)-1) <= cap:
                    return
                while cand:
                    b = cand & -cand
                    cand ^= b
                    x = b.bit_length()-1
                    nxt = live
                    for j in range(1,m):
                        u = E[j] | x
                        for i in range(j):
                            if pc[E[i] | u] > c:
                                nxt &= allow[i,j,m]
                    if nxt:
                        dfs(E+(x,),cand & comp[x],nxt,support | x,common & x,
                            admitted | down[x],code | b)

            try:
                dfs((root,),orig,(1 << 30)-1,root,root,down[root],1 << root)
            except TimeoutError:
                print("partial q",q,"stopped_at", (c,a),dict(stats),flush=True)
                return list(samples.values()),control
    print("complete q",q,dict(stats),"saved_unobstructed_profiles",len(samples),flush=True)
    return list(samples.values()),control

def rot(x,s,n):
    s %= n
    return ((x << s) | (x >> (n-s))) & ((1 << n)-1)

def verify(n,D,t):
    X = [rot(D,s,n) for s in t]
    H = [reduce(and_,(X[i] for i in line)) for line in L]
    full = (1 << n)-1
    B = full ^ D
    assert all(any(rot(B,s,n) & (h | g) == 0 for s in t) for h in H for g in H)
    N = 0
    for m in range(1,128):
        k = reduce(and_,(H[j] for j in bits(m)))
        N += (1 if m.bit_count()%2 else -1) << k.bit_count()
    return dict(n=n,D=list(bits(D)),t=t,H=[list(bits(h)) for h in H],N=N,cap=1 << D.bit_count())

# Independent cyclic realization test. For a fixed placement in prime order
# with two distinct tight sets S,P, normalize D=C union S. For each possible
# d, the first moment forces s=(sum(P)-sum(S))/d mod n. Since s generates
# the group, 1_D(x+s)=1_D(x)+1_S(x+s)-1_P(x+s) reconstructs all of D.
# This tests ALL common cores and all shift tuples for that placement.
def realize(record,n,pos,counts):
    q,c,E,k,U,N0 = record
    emb = [coordmask(pos[j] for j in bits(x)) for x in range(1 << q)]
    tight = sorted({emb[x] for x in U if x.bit_count() == c})
    if len(tight) < 2:
        counts["not_tested_fewer_than_two_tight_sets"] += 1
        return
    S,P = tight[:2]
    base = next(bits(S))
    change = sum(bits(P))-sum(bits(S))
    counts["placements_all_cores_tested"] += 1
    if not change % n:
        return
    for d in range(c,n-q+c+1):
        s = change * pow(d,-1,n) % n
        i = base
        v = 1
        D = 1 << i
        for step in range(1,n):
            i = (i+s) % n
            v += ((S >> i) & 1)-((P >> i) & 1)
            if v not in (0,1):
                break
            D |= v << i
        else:
            C = D & ~S
            if (D.bit_count() != d or C & emb[-1] or S & D != S
                    or rot(D,s,n) != C | P):
                continue
            X = [rot(D,t,n) for t in range(n)]
            t = []
            for row,ui in zip(layouts[k],U):
                required = emb[ui] | (C if any(j < len(E) for j in row) else 0)
                hit = next((t for t,x in enumerate(X) if required & x == required),None)
                if hit is None:
                    break
                t.append(hit)
            else:
                obj = verify(n,D,tuple(t))
                assert obj["N"] >= N0 << C.bit_count() and obj["N"] > obj["cap"]
                print("COUNTEREXAMPLE",obj,flush=True)
                raise SystemExit

start = monotonic()
records = []
controls = []
for q in range(4,8):
    r,ctrl = enum(q,start+170)
    records.extend(r)
    if ctrl:
        controls.append(ctrl)
    if monotonic() > start+170:
        break
if records:
    print("first_unobstructed_abstract_seed",records[0],flush=True)

rng = Random(72731)
counts = Counter()
# The six-pair obstruction is also checked in actual cyclic groups, not
# inferred from the absence of an abstract example in the clutter search.
for n in (23,29,31,37,41,43):
    for record in controls:
        if record[0] == 4:
            for p in combinations(range(1,n),3):
                realize(record,n,(0,)+p,counts)
    for record in records:
        q = record[0]
        for j in range(48):
            realize(record,n,(0,)+tuple(rng.sample(range(1,n),q-1)),counts)
        if monotonic() > start+245:
            break
    if monotonic() > start+245:
        break
print("inverse_cyclic_search",dict(counts),"wins",0,flush=True)
```
