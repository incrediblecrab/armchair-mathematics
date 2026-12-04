```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb

def add(A, m):
    n = len(A)
    return tuple(a | (((m >> i) & 1) << n) for i, a in enumerate(A)) + (m,)

def build(ms):
    A = ()
    for m in ms:
        A = add(A, m)
    return A

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def is_path(A, S):
    d = sorted((A[i] & S).bit_count() for i in bits(S))
    if d != [1, 1] + [2] * (len(d) - 2):
        return False
    seen = S & -S
    while True:
        t = seen
        for i in bits(seen):
            t |= A[i] & S
        if t == seen:
            return seen == S
        seen = t

H = build((0,1,2,4,8,21,41,50,192,283,397,342))
L = (277,298,708,1106,2185,3616)
Fedges = [tuple(j for j,m in enumerate(L) if m >> i & 1) for i in range(12)]
assert all(len(e) == 2 for e in Fedges) and len(set(Fedges)) == 12
nonedges = sorted(set(combinations(range(6),2)) - set(Fedges))
assert sorted(i for e in nonedges for i in e) == list(range(6))
assert all(bool(H[i] >> j & 1) == set(e).isdisjoint(f)
           for i,e in enumerate(Fedges) for j,f in enumerate(Fedges))
print("H = edge-disjointness graph of K_{2,2,2}, parts",nonedges,
      "edge labels in core vertex order",Fedges)

m = L[0]
A = add(add(H,m),1<<12)
for k in (5,6):
    count = sum(is_path(A,sum(1<<i for i in s)) for s in combinations(range(14),k))
    print("leaf witness induced P"+str(k), count, "out of",comb(14,k))

# An independent certificate checker: every immediately safe state must
# have a safe reply to EVERY legal simultaneous move; no matrix reductions.
def verify_instant_fixed_point(A, h):
    n = len(A)
    N = [a | (1 << i) for i,a in enumerate(A)]
    U = (1 << h) - 1
    rowhist = Counter()
    transitions = 0
    for i,j in combinations_with_replacement(range(n),2):
        safe = U & ~(N[i] | N[j])
        rowhist[safe.bit_count()] += 1
        for r in bits(safe):
            for a,b in product(bits(N[i]),bits(N[j])):
                assert N[r] & U & ~(N[a] | N[b])
                transitions += 1
    print("two cops: rows by safe size",sorted(rowhist.items()),
          "states",sum(k*c for k,c in rowhist.items()),
          "ordered successor checks",transitions)
    assert 0 not in rowhist

verify_instant_fixed_point(H,12)
verify_instant_fixed_point(add(H,m),12)
N = [a | (1<<i) for i,a in enumerate(A)]
print("dominating triples in full leaf graph:",
      [(i,j,k) for i,j,k in combinations(range(14),3)
       if (N[i]|N[j]|N[k]) == (1<<14)-1])

# Try an explicit two-move deployment independent of how many other
# gateway types or copies occur. Move (v,v,v)->(v,x,x). If the robber
# is now in M, capture. Otherwise try (x,a,b), with a,b in M chosen
# after observing r. This guards every gateway: x guards unlike types,
# a guards all copies of its own gateway type. Test every reply inside H.
II = build((0,1,2,4,8,17,42,82,100,73,896,1590,1307,1197,9298,5220,3145))
for name,K,masks in [
    ('octahedral',H,L),
    ('II',II,(1066,1109,14400,51593,86692,107282))
]:
    U = (1 << len(K)) - 1
    N = [a | (1<<i) for i,a in enumerate(K)]
    for m in masks:
        misses = []
        good_for_all = []
        pairs = list(combinations_with_replacement(bits(m),2))
        for a,b in pairs:
            if (m|N[a]|N[b]) == U:
                good_for_all.append((a,b))
        for r in bits(U ^ m):
            if not any(not (N[r] & ~(m|N[a]|N[b])) for a,b in pairs):
                misses.append(r)
        print(name,m,"uncovered robber positions",misses,
              "first robber-independent pair",good_for_all[:1],flush=True)
```
