```python
import itertools as it
import math
import random
import time
from collections import Counter
import numpy as np

# Batch the remaining even-shift projections using a necessary parity
# condition for the VERY SAME 4/20 avoidance problem. For any 30 indexed
# terms T, N20(T)+N4(T) modulo 2 depends only on their five low bits.
#
# In F2[C4^5] write X^g=1+Y_g. The augmentation ideal J has J^16=0.
# Expand prod(1+z X^g) = sum_j z^j(1+z)^(30-j) e_j(Y).
# For j<=14 the summand is (1+z^16) times a polynomial of degree <=14,
# so its coefficients at 4 and 20 agree. For j=15 their difference is
# binom(15,5)=1 mod 2. Thus only e15(Y) remains. Replacing Y_g by its
# linear part L_g=sum_j (g_j mod 2)y_j is exact in this top degree.
# The unique top monomial prod y_j^3 has identity coefficient 1.
#
# Delete five distinct unpaired terms from the 35. With O the odd
# parity support and H those five deletions, the parity discrepancy is
# the top coefficient of prod_{x in O-H}(1+L_x) * P, where the SAME
# unknown P=prod_pairs(1+L_x^2) uses only square monomials and has
# constant 1. Each H gives a homogeneous binary equation on just 32
# coefficients of P. A row-space certificate for P[0]=0 eliminates all
# pair parities AND all indexed even shifts over that O at once.

start = time.monotonic()
one = 1
steps = [1 << (2*j) for j in range(5)]
lin = {}
for v in range(32):
    for power in (1,2):
        lin[v,power] = [
            (sum(1 << a for a in range(1024)
                 if ((a >> (2*j)) & 3) < 4-power), power*steps[j])
            for j in range(5) if v >> j & 1
        ]

def factor(f,v,power=1):
    out = f
    for mask,shift in lin[v,power]:
        out ^= (f & mask) << shift
    return out

def inverse(f,v):
    # (1+L)^(-1)=(1+L)(1+L^2).
    return factor(factor(f,v),v,2)

idx = [1023-sum(2*steps[j] for j in range(5) if s>>j&1) for s in range(32)]
def row(f):
    return sum(((f>>k)&1) << s for s,k in enumerate(idx))

def literal(terms):
    D = np.zeros((21,4,4,4,4,4),dtype=np.int64)
    D[(0,)*6] = 1
    for i,g in enumerate(terms):
        h = min(i+1,20)
        D[1:h+1] += np.roll(D[:h],g,axis=(1,2,3,4,5))
    return int(D[(4,0,0,0,0,0)]),int(D[(20,0,0,0,0,0)])

rng = random.Random(4203515)
controls = []
for k in range(16):
    terms = [tuple(rng.randrange(4) for j in range(5)) for i in range(30)]
    f = one
    for g in terms:
        f = factor(f,sum((x%2)<<j for j,x in enumerate(g)))
    n4,n20 = literal(terms)
    assert (n4^n20)&1 == f>>1023
    controls.append((n4^n20)&1)
assert set(controls) == {0,1}
print("30-term identity versus unrestricted integer DP: all 16 matched;",
      "discrepancies",dict(Counter(controls)),flush=True)

def independent(c):
    b = {}
    for x in c:
        while x and x.bit_length() in b:
            x ^= b[x.bit_length()]
        if not x:
            return False
        b[x.bit_length()] = x
    return True

cols = np.array([c for c in it.permutations(range(1,16),4) if independent(c)],
                dtype=np.uint8)
linear = np.zeros((len(cols),16),dtype=np.uint8)
for j in range(4):
    k = 1 << j
    linear[:,k:2*k] = linear[:,:k] ^ cols[:,j,None]
aff = (linear[:,None,:] ^ np.arange(16,dtype=np.uint8)[None,:,None]).reshape(-1,16)
assert len(aff) == 322560
bit = np.array([1 << i for i in range(16)],dtype=np.uint16)
affbits = np.array([sum((((x&a).bit_count()^c)&1) << x for x in range(16))
                    for a in range(16) for c in (0,1)],dtype=np.uint16)

def images(g,U):
    v = np.zeros(len(g),dtype=np.uint16)
    for x in U:
        v |= bit[g[:,x]]
    return v

def supports(o):
    # Classify the smaller complement. The direction stabilizer suffices;
    # all transformations used lift to affine automorphisms of C4^5.
    h = 32-o
    for d in range(h//2+1):
        seenD = set()
        for D in it.combinations(range(16),d):
            dm = sum(1 << x for x in D)
            if dm in seenD:
                continue
            v = images(aff,D)
            seenD.update(map(int,np.unique(v)))
            gd = aff[v == dm]
            seenS = set()
            for S in it.combinations(sorted(set(range(16))-set(D)),h-2*d):
                sm = sum(1 << x for x in S)
                if sm in seenS:
                    continue
                v = images(gd,S)
                seenS.update(map(int,np.unique(v)))
                gg = gd[v == sm]
                delta = np.unique(affbits & sm)
                seenB = set()
                B = sm
                while True:
                    if B not in seenB:
                        u = images(gg,[x for x in S if B >> x & 1])
                        orb = np.unique(u[:,None] ^ delta[None,:])
                        seenB.update(map(int,orb))
                        missing = set(D)|{x+16 for x in D}|{x+16*((B>>x)&1) for x in S}
                        yield tuple(x for x in range(32) if x not in missing), \
                              (len(aff)//len(gg))*len(orb)
                    if B == 0:
                        break
                    B = (B-1)&sm

def test(O,order):
    f = one
    for x in O:
        f = factor(f,x)
    basis, kept = {}, []
    for count,I in enumerate(order,1):
        h = f
        for i in I:
            h = inverse(h,O[i])
        r = row(h)
        v,trace = r,1 << len(kept)
        while v and (p := v.bit_length()-1) in basis:
            a,c = basis[p]
            v ^= a
            trace ^= c
        if not v:
            continue
        kept.append((I,r))
        basis[v.bit_length()-1] = v,trace
        if v == 1:
            cert = [J for j,(J,r0) in enumerate(kept) if trace>>j&1]
            # Replay the actual omissions with no inverse factors, and
            # verify the XOR implies constant coefficient P[0]=0.
            check = 0
            for J in cert:
                h = 1
                for j,x in enumerate(O):
                    if j not in J:
                        h = factor(h,x)
                check ^= row(h)
            assert check == 1
            return count,cert,len(basis)
    return count,None,len(basis)

for o in (31,29,27,25,23,21,19,17):
    # Randomized order only affects certificate size. For an unresolved
    # representative the procedure exhausts EVERY five-single deletion.
    order = list(it.combinations(range(o),5))
    rng.shuffle(order)
    stats, ranks, sizes = Counter(), Counter(), Counter()
    reps = 0
    worst = 0
    bad = []
    example = None
    for O,w in supports(o):
        used,cert,rank = test(O,order)
        reps += 1
        worst = max(worst,used)
        stats[cert is not None] += w
        if cert is None:
            ranks[rank] += w
            if len(bad)<4:
                bad.append((O,w,rank))
        else:
            sizes[len(cert)] += 1
            if example is None or len(cert)<len(example[1]):
                example = O,cert
        if time.monotonic()-start > 255:
            print("PARTIAL layer",o,"reps",reps,"labelled dispositions",dict(stats),
                  "unresolved ranks",dict(ranks),"examples",bad,flush=True)
            raise SystemExit
    assert sum(stats.values()) == math.comb(32,o)
    print("Odd classes",o,"orbits",reps,"labelled supports by exclusion",dict(stats),
          "max systems rows read",worst,"certificate sizes on reps",sorted(sizes.items()),
          "unresolved ranks",dict(ranks),"unresolved examples",bad,flush=True)
    if o == 31 and example:
        print("Auditable example: odd residues, then five-deletion tuples indexing that list:",
              example,flush=True)
```
