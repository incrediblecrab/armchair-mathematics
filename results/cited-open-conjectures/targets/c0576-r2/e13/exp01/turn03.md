```python
from itertools import combinations
from collections import Counter

v = [1 << i for i in range(6)] + [63 ^ (1 << i) for i in range(6)] + [63]
E, tip = 8191, 4096
span = [1] * 8192
rk = [0] * 8192
cl = [0] * 8192
for m in range(8192):
    if m:
        b = m & -m
        s = span[m ^ b]
        u = v[b.bit_length()-1]
        if not (s >> u) & 1:
            h = s
            while h:
                j = h & -h
                s |= 1 << ((j.bit_length()-1) ^ u)
                h ^= j
        span[m] = s
    rk[m] = span[m].bit_count().bit_length()-1
    cl[m] = sum(1 << i for i,u in enumerate(v) if (span[m] >> u) & 1)

F = [m for m in range(8192) if cl[m] == m and rk[m] == 4]
n = len(F)
assert n == 260
is_tip = [int(bool(f & tip)) for f in F]
T = sum(t << i for i,t in enumerate(is_tip))
A = (1 << n)-1
adj = [sum(1 << j for j,g in enumerate(F) if cl[f|g] == E) for f in F]
tight = [sum(1 << j for j,g in enumerate(F) if cl[f|g] == E and rk[f&g] == 2)
         for f in F]
pairs = list(combinations(range(4),2))
triples = list(combinations(range(4),3))

# Definition 1.1 supplies nonnegative aggregate masses on interval atoms:
# [0,B] gives monotonicity from nonnegative point masses; then on [P,B]
# each atom C\P has mass >= z(C)-z(P) >= 0. Intermediate flat differences
# are unions of these atoms. The following cuts use only those masses.
def cut(q):
    for i,j in pairs:
        p = q[i] & q[j]
        assert rk[p] <= 2 and cl[q[i]|q[j]] == E
        if rk[p] < 2:
            # [P,E]: 2(4-z(P)) <= 7-z(P), but z(P)=0.
            return "shallow pair", (p, q[i], q[j], E)
    # All six pair meets now have z(P)=1, by the same cut and the cap.
    for i,j,k in triples:
        p = q[i] & q[j] & q[k]
        if rk[p] == 2:
            assert p == q[i]&q[j] == q[i]&q[k] == q[j]&q[k]
            # [P,E]: three disjoint demands 3, supply 6.
            return "triple line", (p, q[i], q[j], q[k], E)
    for i,j,k in triples:
        x = q[i] & q[j] & q[k]
        if x:
            p = q[i] & q[j]
            h = cl[p | q[k]]
            assert rk[x] == 1 and rk[h] == 5 and (p & q[k]) == x
            # [X,H]: H contains a mark, so z(H)=4. P and F_k
            # are disjoint outside X, demanding 1+4 with supply 4.
            return "triple point", (x, p, q[k], h)
    assert max(sum((f >> i)&1 for f in q) for i in range(13)) <= 2
    # [0,E]: all four marks demand 16; each unit counted at most twice.
    return "empty flag", (16,14)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def rooted(graph,root,allowed):
    nbr = graph[root] & allowed
    for i in bits(nbr):
        ni = nbr & graph[i] & ~((2 << i)-1)
        for j in bits(ni):
            ks = ni & graph[j] & ~((2 << j)-1)
            if ks:
                yield i,j,ks

# Check transitivity used in unrooting. Permutations and even leg swaps
# are linear automorphisms: swapping S sends e_i to e_i + 1[i in S]t.
from itertools import permutations
def root_orbit(m):
    out = set()
    for pi in permutations(range(6)):
        l = sum(1 << pi[i] for i in range(6) if m >> i & 1)
        h = sum(1 << pi[i] for i in range(6) if m >> (i+6) & 1)
        for s in range(64):
            if s.bit_count() % 2 == 0:
                u = (l ^ h) & s
                out.add((l ^ u) | ((h ^ u) << 6) | (m & tip))
    return out

counts, examples = Counter(), {}
for rootflat in (15, tip|7|(7<<6)):
    root = F.index(rootflat)
    tr = is_tip[root]
    orbit = root_orbit(rootflat)
    assert orbit == {f for f in F if bool(f&tip) == bool(tr)}
    allowed = A if tr else A ^ T
    raw, good, classified = Counter(), Counter(), Counter()
    for i,j,ks in rooted(adj,root,allowed):
        base = tr + is_tip[i] + is_tip[j]
        raw[base] += (ks & ~T).bit_count()
        raw[base+1] += (ks & T).bit_count()
    for i,j,ks in rooted(tight,root,allowed):
        for k in bits(ks):
            q = tuple(sorted((rootflat,F[i],F[j],F[k])))
            nt = tr + is_tip[i] + is_tip[j] + is_tip[k]
            good[nt] += 1
            kind,cert = cut(q)
            assert kind != "shallow pair"
            classified[nt,kind] += 1
            examples.setdefault(kind,(q,cert))
    for nt,c in raw.items():
        classified[nt,"shallow pair"] += c-good[nt]
    for (nt,kind),c in classified.items():
        if c:
            # A quadruple with any tip marks can be rooted at each such
            # mark; a quadruple with none can be rooted at all four.
            div = nt if tr else 4
            assert c*len(orbit) % div == 0
            counts[nt,kind] += c*len(orbit)//div

perm = [1,2,0,4,5,3,7,8,6,10,11,9,12]
def rot(m):
    return sum(1 << p for i,p in enumerate(perm) if m >> i & 1)
orb = {tuple(sorted({f,rot(f),rot(rot(f))})) for f in F}
fixed = [o[0] for o in orb if len(o)==1]
assert len(fixed)==2
inv = Counter()
for f in fixed:
    for o in orb:
        if len(o)!=3:
            continue
        q = tuple(sorted((f,)+o))
        if all(cl[q[i]|q[j]] == E for i,j in pairs):
            kind,cert = cut(q)
            inv[sum(bool(g&tip) for g in q),kind] += 1
            examples.setdefault(kind,(q,cert))

print("All labelled pairwise-spanning quadruples, by #tip marks and exact obstruction:")
for nt in range(5):
    row = {kind:c for (k,kind),c in sorted(counts.items()) if k==nt}
    print(nt,row,"total",sum(row.values()))
print("Total excluded:",sum(counts.values()))
print("Invariant counts:",sorted(inv.items()),"total",sum(inv.values()))
print("Examples (four masks; certificate masks or demand/capacity):",examples)
```
