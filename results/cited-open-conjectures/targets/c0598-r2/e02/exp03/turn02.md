```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import reduce
from operator import and_, or_
from math import comb

samples = {
    21: "90022 90005 a 90014 90028 11 680 540 680 540 1b4bc0 d1400 aa800 11d000 8a400 117000 2ac1b 51400 a0800 145c1b 8a400",
    24: "24fc22 90005 a07c0a 248014 d8028 a00011 200280 140 200280 140 94805 91405 92805 95005 92405 b10019 a2fc12 250000 aa0019 b47c12 88000 8f816d 800000 6d8024",
}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def audit(n, text):
    A = [int(x, 16) for x in text.split()]
    full = (1 << n) - 1
    V = range(n)
    C = [A[i] | (1 << i) for i in V]
    assert len(A) == n
    assert all(0 <= A[i] <= full and not (A[i] >> i & 1) for i in V)
    assert all((A[i] >> j & 1) == (A[j] >> i & 1) for i,j in combinations(V,2))

    def hood(m):
        return reduce(or_, (C[i] for i in bits(m)), 0)

    def components(m):
        while m:
            s = m & -m
            while (new := m & hood(s)) != s:
                s = new
            yield s
            m ^= s

    def core(m):
        while True:
            for v in bits(m):
                if any(not (m & C[v] & ~C[w]) for w in bits(m & A[v])):
                    m ^= 1 << v
                    break
            else:
                return m

    assert list(components(full)) == [full]
    rings = [list(range(6)),list(range(6,10)),list(range(10,15)),list(range(15,21))]
    for b in rings:
        mask = sum(1 << x for x in b)
        for i,v in enumerate(b):
            assert A[v] & mask == (1 << b[i-1]) | (1 << b[(i+1)%len(b)])
    for i,b in enumerate(rings[1:]):
        assert all(not ((C[i] | C[i+3]) >> v & 1) for v in b)

    paths = {}
    for h in (5,6):
        count = 0
        for t in combinations(V,h):
            m = sum(1 << x for x in t)
            if sorted((A[x]&m).bit_count() for x in t) == [1,1]+[2]*(h-2):
                count += int(next(components(m)) == m)
        paths[h] = count
    assert paths[6] == 0
    for g in range(1,n+1):
        dom = [t for t in combinations(V,g) if reduce(or_,(C[x] for x in t)) == full]
        if dom:
            break
    assert g >= 4
    print("ORDER",n,"edges",sum(m.bit_count() for m in A)//2,
          "six_sets_checked",comb(n,6),"induced_paths_by_order",paths,
          "domination_number",g,"number_of_minimum_dominating_sets",len(dom),
          "first_minimum_set",dom[0],flush=True)

    def solve(starts, next_ids, base):
        # W at horizon h contains starts surviving h cop turns.
        W = base[:]
        horizon = 1
        first = None
        while True:
            if first is None and 0 in W:
                first = (horizon, starts[W.index(0)])
            halos = [hood(m) for m in W]
            new = [base[i] & reduce(and_,(halos[j] for j in js))
                   for i,js in enumerate(next_ids)]
            assert all((m & ~w) == 0 for m,w in zip(new,W))
            if W == new:
                return first, sum(m != 0 for m in W)
            W = new
            horizon += 1

    mobile_moves = [list(bits(m)) for m in C]
    def fixed_guards(guards):
        R = full & ~reduce(or_,(C[x] for x in guards),0)
        return solve(list(V),mobile_moves,[R & ~m for m in C])

    single = fixed_guards(())
    pairs = list(combinations_with_replacement(V,2))
    ids = {p:i for i,p in enumerate(pairs)}
    moves = [sorted({ids[tuple(sorted(t))] for t in product(mobile_moves[a],mobile_moves[b])})
             for a,b in pairs]
    double = solve(pairs,moves,[full & ~(C[a]|C[b]) for a,b in pairs])
    print("UNRESTRICTED",n,"one_cop",single,"two_cops",double,
          "(first guaranteed capture horizon and opening; number of placements with an eternal safe start)",
          flush=True)

    one_guard = Counter()
    two_guards = Counter()
    cross = Counter()
    opposite = []
    first_gap = None
    for a in V:
        win,_ = fixed_guards((a,))
        one_guard[win[0] if win else "robber wins"] += 1
    for a,b in combinations(V,2):
        R = full & ~(C[a] | C[b])
        cores = [core(m) for m in components(R)]
        residual_pass = any(m.bit_count() > 1 for m in cores)
        win,eternal = fixed_guards((a,b))
        horizon = win[0] if win else "robber wins"
        two_guards[horizon] += 1
        cross[(residual_pass,win is None)] += 1
        assert win is not None or residual_pass
        if residual_pass and win is not None and first_gap is None:
            first_gap = (a,b,[list(bits(m)) for m in cores],win)
        if a < 3 and b == a+3:
            opposite.append((a,b,residual_pass,win,eternal))
    print("FIXED",n,"one_guard_plus_one_mobile_by_capture_horizon",dict(one_guard),
          "two_distinct_guards_plus_one_mobile_by_capture_horizon",dict(two_guards),
          "counts_(nondismantlable_residual,robber_beats_mobile_in_whole_graph)",dict(cross),
          "assigned_opposites_(a,b,residual_pass,winning_horizon_and_mobile_opening,eternal_placements)",
          opposite,"first_gap_(a,b,residual_cores,winning_horizon_and_mobile_opening)",first_gap,
          flush=True)

for n,text in samples.items():
    audit(n,text)
```
