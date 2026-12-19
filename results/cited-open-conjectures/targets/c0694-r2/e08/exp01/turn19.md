```python
from itertools import permutations, combinations
from collections import Counter
from math import factorial, prod

# Extract unrestricted parity constraints with the common totals LEFT FREE.
# An odd common total can force two fifth-marker projections to differ
# even when the pinned edge incidences in those projections are identical.
I = bytes(range(16))
U = tuple(range(4, 16))
T = tuple(combinations(I, 2))
W = [(0,) + z for z in permutations((1, 2, 3))]

def sw(g, i, j):
    a = bytearray(g)
    a[i], a[j] = a[j], a[i]
    return bytes(a)

def cycle(w):
    a = bytearray(I)
    for i, j in zip(w, w[1:] + w[:1]):
        a[i] = j
    return bytes(a)

def insert(g, i, p):
    a = bytearray(g)
    a[i], a[p] = p, a[i]
    return bytes(a)

def canon(g, m):
    a = bytearray(I)
    seen = set(range(m))
    v = m
    for i in range(m):
        j, x = i, g[i]
        while x >= m:
            seen.add(x)
            a[j] = v
            j, v, x = v, v + 1, g[x]
        a[j] = x
    ds = []
    for i in I[m:]:
        if i in seen:
            continue
        j, d = i, 0
        while j not in seen:
            seen.add(j)
            j, d = g[j], d + 1
        ds.append(d)
    for d in sorted(ds, key=lambda x: (x == 1, x)):
        for j in range(v, v+d-1):
            a[j] = j+1
        a[v+d-1] = v
        v += d
    return bytes(a)

def orbit_size(g, m):
    seen = set()
    ds = Counter()
    for i in I:
        if i in seen:
            continue
        j, w = i, []
        while j not in seen:
            seen.add(j)
            w.append(j)
            j = g[j]
        if min(w) >= m:
            ds[len(w)] += 1
    return factorial(16-m)//prod(d**v*factorial(v) for d, v in ds.items())

def fiber(g):
    r = Counter()
    for p in U:
        a = sw(g, 4, p)
        b = bytes(4 if x == p else p if x == 4 else x for x in a)
        r[canon(b, 5)] += 1
    assert all(12*orbit_size(b, 5) == m*orbit_size(g, 4) for b, m in r.items())
    return r

def erase(g):
    h = bytearray(I)
    for i in range(4):
        x = g[i]
        while x >= 4:
            x = g[x]
        h[i] = x
    return bytes(h)

bases = [bytes(s)+I[4:] for s in permutations(range(4))
         if not sum(a>b for a,b in combinations(s,2))%2]
pin = {canon(sw(cycle(w), 4, 5), 4): i for i,w in enumerate(W)}
F = set()
inc = []
for h in bases:
    q = sw(h, 4, 5)
    row = Counter(canon(sw(q,i,j),4) for i,j in T)
    for o in row:
        row[o], rem = divmod(66*row[o], orbit_size(o,4))
        assert not rem
    # Verify the full row BEFORE reducing modulo 2. Types in "nine":
    # a consecutive pair in one marked gap; one insertion and a detached
    # swap; a detached outside 3-cycle. All nine erase to h.
    gg3 = bytearray(h)
    gg3[4:7] = bytes((5,6,4))
    nine = ([canon(insert(insert(h,i,4),4,5),4) for i in range(4)]
            + [canon(sw(insert(h,i,4),5,6),4) for i in range(4)]
            + [canon(bytes(gg3),4)])
    expected = Counter({canon(h,4):66, canon(sw(q,6,7),4):2})
    for i,j in combinations(range(4),2):
        expected[canon(sw(q,i,j),4)] += 1
    for j,o in enumerate(nine):
        expected[o] += 3 if j==8 else 1
    assert expected == row and len(set(nine)) == 9
    assert all(erase(o)==h for o in nine)
    assert all(sum(m%2 for m in fiber(o).values()) == 2 for o in nine)
    if h==I:
        assert all(sum(j!=v for j,v in enumerate(o)) in (3,4) for o in nine)
        continue
    assert F.isdisjoint(nine)
    F.update(nine)
    surviving = {o for o,a in row.items() if a%2 and o not in nine
                 and sum(j!=v for j,v in enumerate(o)) not in (3,4)}
    assert surviving <= pin.keys()
    inc.append(sum(1<<pin[o] for o in surviving))
    print("marked h images",list(h[:4]),"edge-incidence mask",hex(inc[-1]),
          "odd free parent terms",len(nine))
assert len(inc)==11 and len(F)==99

# Bits s[i] indicate selection of an outer swap rather than a 5-cycle.
# Each output bit 1 requires a distinct odd free parent X. For each such
# parent at least TWO suborbits B have odd m_B X, so for ANY pairing of
# the twelve markers at least two (B,marker-pair) discrepancies are needed.
syndromes = {s:sum(((s&m).bit_count()%2)<<j for j,m in enumerate(inc))
             for s in range(64)}
for k in range(7):
    hist = Counter(t.bit_count() for s,t in syndromes.items() if s.bit_count()==k)
    print("number of edge rows",k,"forced-odd free-parent lower bound -> edge masks",
          sorted(hist.items()))
piv = {}
for v in inc:
    while v:
        j = v.bit_length()
        if j not in piv:
            piv[j] = v
            break
        v ^= piv[j]
print("syndrome map rank",len(piv),"zero-syndrome edge masks",
      [hex(s) for s,t in syndromes.items() if not t])
t = syndromes[63]
print("all-edge syndrome",hex(t),"forced odd free parents >=",t.bit_count(),
      "fifth-marker paired suborbit parity discrepancies >=",2*t.bit_count())
print("natural disjoint-edge endpoint pairing: pin discrepancies = 0;",
      "equal projected vectors within every endpoint pair impossible:",
      bool(t))
```
