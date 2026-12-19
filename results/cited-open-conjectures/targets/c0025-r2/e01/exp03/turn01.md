```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod

# Fuse into GL(8,2) first. Over a fixed rational canonical matrix A,
# Sp-classes are the C_GL(A)-orbits on A-invariant symplectic forms B.
# Such a class is missed by O+ iff A fixes no plus refinement of B.
n = 8
E = [1 << i for i in range(n)]
pairs = list(combinations(range(n), 2))
mon = [x | sum(((x >> i) & (x >> j) & 1) << (n+k)
               for k, (i,j) in enumerate(pairs)) for x in range(256)]

def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def mul(a,b):
    z = 0
    while b:
        if b & 1: z ^= a
        a <<= 1
        b >>= 1
    return z

def pp(f,e):
    p = 1
    for _ in range(e): p = mul(p,f)
    return p

def null(rows, width):
    piv = {}
    for u in rows:
        while u:
            i = u.bit_length()-1
            if i not in piv:
                piv[i] = u
                break
            u ^= piv[i]
    out = []
    for j in range(width):
        if j in piv: continue
        v = 1 << j
        for i in sorted(piv):
            if (v & piv[i]).bit_count() & 1: v |= 1 << i
        out.append(v)
    return out

def linear_table(cols):
    t = [0]
    for c in cols: t += [v ^ c for v in t]
    return t

irreducibles = []
for f in range(3, 512, 2):
    if all(rem(f,h) for h in irreducibles if 2*(h.bit_length()-1) <= f.bit_length()-1):
        irreducibles.append(f)

bundles = []
for f in irreducibles:
    fr = int(bin(f)[2:][::-1],2)
    if f > fr: continue
    fs = [f] if f == fr else [f,fr]
    for e in range(1,1+n//((f.bit_length()-1)*len(fs))):
        bundles.append(((f.bit_length()-1)*len(fs)*e, [(h,e) for h in fs]))

def types(left,start=0):
    if left == 0:
        yield []
    for j in range(start,len(bundles)):
        d, blocks = bundles[j]
        if d <= left:
            for tail in types(left-d,j): yield blocks+tail

def glcentral(blocks):
    c = Fraction(1)
    for f in set(f for f,e in blocks):
        q = 1 << (f.bit_length()-1)
        es = [e for h,e in blocks if h == f]
        c *= q**sum(min(i,j) for i in es for j in es)
        for k in Counter(es).values():
            for i in range(1,k+1): c *= Fraction(q**i-1,q**i)
    assert c.denominator == 1
    return int(c)

def centralizer_generators(data):
    for f,e,p,s,a in data:
        for h,k,r,t,b in data:
            if f != h: continue
            if a == b:
                known = {1}
                ys = []
                for y in range(2,1 << s):
                    if not rem(y,f) or y in known: continue
                    ys.append(y)
                    old = tuple(known)
                    v = y
                    while v not in known:
                        known.update(rem(mul(v,w),p) for w in old)
                        v = rem(mul(v,y),p)
            else:
                u = pp(f,max(0,k-e))
                ys = [u << i for i in range((f.bit_length()-1)*min(e,k))]
            for y in ys:
                cols = E.copy()
                for j in range(s):
                    cols[a+j] = (0 if a == b else E[a+j]) ^ (y << b)
                    y = rem(y << 1,r)
                yield cols

def wedge_map(cols):
    rows = [(mon[cols[i]^cols[j]] ^ mon[cols[i]] ^ mon[cols[j]]) >> n
            for i,j in pairs]
    bits = [sum(((r >> i) & 1) << j for j,r in enumerate(rows)) for i in range(28)]
    return [linear_table(bits[i:i+7]) for i in range(0,28,7)]

certificate = []
mass = Fraction()
for blocks in types(n):
    if sum(f == 3 for f,e in blocks) > 3:
        continue  # a totally singular subspace of a minus 8-space has dim <= 3
    data, cols = [], []
    for f,e in blocks:
        p = pp(f,e)
        s, a = p.bit_length()-1, len(cols)
        data.append((f,e,p,s,a))
        cols.extend(rem(2 << j,p) << a for j in range(s))
    A = linear_table(cols)
    F = [v for v in range(256) if A[v] == v]
    rows = [mon[A[x]] ^ mon[x] for x in range(256) if 1 <= x.bit_count() <= 2]
    basis = null(rows+[mon[v] for v in F],36)
    truths = [sum(((w & u).bit_count() & 1) << x for x,u in enumerate(mon))
              for w in basis]
    missed = set()
    truth = w = hits = 0
    for i in range(1,1 << len(basis)):
        j = (i & -i).bit_length()-1
        truth ^= truths[j]
        w ^= basis[j]
        if truth.bit_count() == 136:  # exactly the nondegenerate minus forms
            missed.add(w >> n)
            hits += 1
    if not missed: continue
    assert hits == len(F)*len(missed)
    c = glcentral(blocks)
    mass += Fraction(len(missed),c)
    order, cur = 1, cols[:]
    while cur != E:
        order += 1
        cur = [A[v] for v in cur]
    gens = [wedge_map(T) for T in centralizer_generators(data)]
    while missed:
        rep = min(missed)
        seen = {rep}
        stack = [rep]
        while stack:
            v = stack.pop()
            for u0,u1,u2,u3 in gens:
                z = u0[v&127]^u1[(v>>7)&127]^u2[(v>>14)&127]^u3[v>>21]
                if z not in seen:
                    assert z in missed
                    seen.add(z)
                    stack.append(z)
        missed -= seen
        assert c % len(seen) == 0
        certificate.append((order,tuple(blocks),hex(rep),c//len(seen)))

by_order = defaultdict(Fraction)
for order, blocks, B, central in sorted(certificate):
    print("order, (irreducible bitmask, exponent) blocks, polar mask, |C_Sp|:",
          order,blocks,B,central)
    by_order[order] += Fraction(1,central)
assert sum(by_order.values()) == mass
G = 2**16 * prod(4**i-1 for i in range(1,5))
print("missed classes:",len(certificate),"mass by order:",dict(sorted(by_order.items())))
print("|G|, derangements, delta, delta-89/325:",G,G*mass,mass,mass-Fraction(89,325))
```
