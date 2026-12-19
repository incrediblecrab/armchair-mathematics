```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import sys
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

# Check for separately installed ordinary-table data even if GAP is not on PATH.
for root in {Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
             Path(sys.prefix) / "share/gap/pkg"}:
    if root.is_dir():
        for pkg in root.iterdir():
            if pkg.name.lower().startswith("ctbllib"):
                print("Local character table data:", pkg, flush=True)

data = """
000102030405060708090a0b0c0d0e0f1011121314151617 1
17160b0f1109130d14051002150712030a040e06080c0100 31878
0001040a02150807060b03090c0d0e131612110f14051017 11385
13030804010511070d15060b09020e160f0a1217140c1000 226688
17000c10120a140e15061103160813040b050f07090d0201 485760
000703040a0615010513020f0c0d17091116100b1408120e 1912680
0b0612090710010f0d170e0a03080014150502160411130c 637560
1609000e15010b050c071210030208060f170414110a0d13 2550240
04070214030512060d1715110b0c090f01081013160e000a 4080384
0b0d0a08160f14090c13170602150e050010120711010403 10200960
0211091013030c0b0716170d000f04120e140805150a0601 10200960
0112141308110907170f0a16000b040e101505020d0c0306 11658240
0a07140911050d0c170b00011013080e160206120f150304 15301440
100a120905110415000c01171408160e13030d0f0706020b 12241152
1615060305010b02000c0d1017040708141209130f110e0a 22256640
0a100e050904110c1715160008140112060f07030d130b02 20401920
17020e12140c161000081305010a15060d0711090b0f0403 20401920
16070c12130d0a010008040217100e030b060914150f1105 34974720
0213151409120a0817100b00010c050f111606030e0d0407 32643072
011012140209110e000d171613080a0c04050b0f06030715 23316480
17010d11130b150f16071204000914050c0610080a0e0302 21288960
"""
strata = [(tuple(bytes.fromhex(s)), int(n)) for s,n in
          (row.split() for row in data.strip().splitlines())]
I = tuple(range(24))
ALL = (1 << 24) - 1
M = 244823040
N = 8292375
H = 2048*M
G = N*H
assert sum(m for _,m in strata) == M
def canon(w):
    return w ^ ALL if w >> 23 else w
def apply(p,w):
    r = 0
    while w:
        b = w & -w
        r |= 1 << p[b.bit_length()-1]
        w ^= b
    return r
def bits(w):
    return np.array([w>>i & 1 for i in I], dtype=np.int64)

poly = sum(1 << i for i in (0,2,4,5,6,10,11))
cb = [(poly << k) | (1 << 23) for k in range(12)]
code = [0]
for w in cb:
    code += [x^w for x in code]
signs = [w for w in code if not w>>23]
octads = [w for w in code if w.bit_count()==8]

E = np.eye(24, dtype=np.int64)
columns = ([4*(E[i]-E[23]) for i in range(23)] + [8*E[23]]
           + [2*bits(w) for w in cb] + [np.ones(24,dtype=np.int64)-4*E[23]])
B0 = hermite_normal_form(Matrix(np.column_stack(columns)))
B = np.array(B0.tolist(), dtype=np.int64)
V = np.array((8*B0.inv()).tolist(), dtype=np.int64)
assert np.array_equal(V@B,8*E)
gram = (B.T@B)//8
weights = 1 << np.arange(24,dtype=np.int64)
polar = list(map(int,(gram&1)@weights))
diag = int(((gram.diagonal()//2)&1)@weights)

def dual(x):
    y = 0
    while x:
        b = x & -x
        y ^= polar[b.bit_length()-1]
        x ^= b
    return y
def q(x):
    val = (x & diag).bit_count()
    while x:
        b = x & -x
        x ^= b
        val += (x & polar[b.bit_length()-1]).bit_count()
    return val & 1

# Count zeros on the fixed space by splitting off hyperbolic/anisotropic
# planes. This does not construct or consult the previous frame indicator.
def singular_count(K):
    K = K.copy()
    d = len(K)
    planes = arf = 0
    while K:
        a = K.pop()
        A = dual(a)
        j = next((i for i,x in enumerate(K) if (x&A).bit_count()&1),None)
        if j is None:
            if q(a):
                return 1 << (d-1)
            continue
        b = K.pop(j)
        C = dual(b)
        arf ^= q(a) & q(b)
        planes += 1
        K = [x ^ (a if (x&C).bit_count()&1 else 0)
               ^ (b if (x&A).bit_count()&1 else 0) for x in K]
    return ((1<<d) + (1-2*arf)*(1<<(d-planes)))//2

def kernel(pi,w):
    T = V@(((1-2*bits(w))[:,None]*B)[list(pi)])
    assert np.all(T%8==0)
    cols = ((((T//8)&1)^E).T)@weights
    piv = {}
    out = []
    for i,c in enumerate(cols):
        x,u = int(c),1<<i
        while x and x.bit_length() in piv:
            y,v = piv[x.bit_length()]
            x,u = x^y,u^v
        if x:
            piv[x.bit_length()] = (x,u)
        else:
            out.append(u)
    return out

hist = Counter()
for p,mass in strata:
    pi = tuple(sorted(I,key=p.__getitem__))
    singles = [i for i in I if p[i]==i]
    pairs = [(1<<i)|(1<<p[i]) for i in I if i<p[i] and p[p[i]]==i]
    image = {canon(v^apply(pi,v)) for v in signs}
    nullity_size = 2048//len(image)

    # Count invariant minimal-vector pairs separately in the three
    # coordinate shapes (4^2), (2^8), and (3,1^23), up to signs.
    oct_lookup = []
    for o in octads:
        if apply(p,o)!=o:
            continue
        support = [i for i in I if o>>i&1]
        counts = Counter()
        for r in (0,2,4,6):
            for subset in combinations(support[1:],r):
                t = sum(1<<i for i in subset)
                v = t ^ apply(pi,t)
                counts[v] += 1
                counts[v^o] += 1
        assert sum(counts.values())==128
        oct_lookup.append((o,counts))
    def minimal(w):
        neg = sum(w>>i&1 for i in singles)
        two = 2*(comb(neg,2)+comb(len(singles)-neg,2)
                 +sum((w&u).bit_count()!=1 for u in pairs))
        eight = sum(table[w&o] for o,table in oct_lookup)
        odd = len(singles)*nullity_size if w in image else 0
        return two+eight+odd

    left = set(signs)
    while left:
        w = min(left)
        if p==I:
            # Golay octads and dodecads each form one M24 orbit;
            # quotienting by the all-ones sign identifies complementary words.
            m = min(w.bit_count(),24-w.bit_count())
            orbit = {v for v in left if min(v.bit_count(),24-v.bit_count())==m}
        else:
            orbit = {w^u for u in image}
        assert orbit<=left
        left -= orbit
        K = kernel(pi,w)
        sing = singular_count(K)
        co3 = (1<<len(K))-sing
        co2 = minimal(w)
        f = (1<<len(K))-1-co2-co3
        assert f>0
        if p==I and w==0:
            print("identity: all nonzero, Co2 orbit, Co3 orbit, frames:",
                  (1<<len(K))-1,co2,co3,f,flush=True)
            assert (co2,co3,f)==(98280,8386560,N)
        hist[f] += mass*len(orbit)

assert sum(hist.values())==H
assert sum(k*n for k,n in hist.items())==6*H
assert all(N*n%k==0 for k,n in hist.items())
D = G-sum(N*n//k for k,n in hist.items())
print("Independent fixed-frame histogram:",sorted(hist.items()))
print("D =",D,"delta =",Fraction(D,G),"325D-89|G| =",325*D-89*G)
print("Lower bound using only the number of unique-frame fixers:",
      Fraction(H-hist[1],2*H))
assert D==2340281638782500864
```
