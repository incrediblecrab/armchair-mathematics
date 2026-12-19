```python
from collections import Counter
from fractions import Fraction
from math import gcd
from sympy import primitive_root

# Reconstruct the cyclic columns and all seven maximal rows of the J1
# table, using the ATLAS list of maximal subgroup isomorphism types.
# No fusion map or class-size table for J1 is assumed.
N = 175560

def group(n, gens):
    identity = bytes(range(n))
    shifts = [bytes(g) + bytes(range(n, 256)) for g in gens]
    els, seen = [identity], {identity}
    for v in els:
        for s in shifts:
            w = v.translate(s)
            if w not in seen:
                seen.add(w)
                els.append(w)
    return els

def perm(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for a,b in zip(c,c[1:]+c[:1]):
            p[a] = b
    return bytes(p)

def direct(n,m,g,h):
    return [bytes(s)+bytes(range(n,n+m)) for s in g] + [
        bytes(range(n))+bytes(n+j for j in t) for t in h]

def affine(p,k):
    a = pow(int(primitive_root(p)),(p-1)//k,p)
    return [bytes((i+1)%p for i in range(p)), bytes((i*a)%p for i in range(p))]

def gf8(a,b):
    v = 0
    while b:
        if b&1:
            v ^= a
        b >>= 1
        a <<= 1
        if a&8:
            a ^= 11
    return v

A5 = [perm(5,[0,1,2]),perm(5,[0,1,2,3,4])]
s3 = [perm(3,[0,1]),perm(3,[0,1,2])]
maxima = [
    ("PSL2(11)",12,[bytes([(i+1)%11 for i in range(11)]+[11]),
                     bytes([11]+[(-pow(i,-1,11))%11 for i in range(1,11)]+[0])],660),
    ("2^3:7:3",8,[bytes(i^1 for i in range(8)),bytes(gf8(2,i) for i in range(8)),
                  bytes(gf8(i,i) for i in range(8))],168),
    ("2 x A5",7,direct(2,5,[perm(2,[0,1])],A5),120),
    ("19:6",19,affine(19,6),114),
    ("11:10",11,affine(11,10),110),
    ("S3 x D10",8,direct(3,5,s3,affine(5,2)),60),
    ("7:6",7,affine(7,6),42),
]
normal = {1:N}
data = []
for name,n,gens,h in maxima:
    els = group(n,gens)
    assert len(els)==h
    ident = els[0]
    tail = bytes(range(n,256))
    tbl = {s:s+tail for s in els}
    invtbl = {s:bytes(s.index(i) for i in range(n))+tail for s in els}
    counts = Counter()
    seen = set()
    for g in els:
        if g in seen:
            continue
        pw = [ident]
        t = g
        while t!=ident:
            pw.append(t)
            t = t.translate(tbl[g])
        k = len(pw)
        prim = [a for i,a in enumerate(pw) if gcd(i,k)==1]
        conj = {a.translate(tbl[s]) for a in [] for s in []}
        conj = {bytes(invtbl[s][:n]).translate(tbl[a]).translate(tbl[s])
                for s in els for a in prim}
        assert conj.isdisjoint(seen)
        seen.update(conj)
        orbit,r = divmod(len(conj),len(prim))
        assert not r and h%orbit==0
        counts[k] += orbit
        normal[k] = max(normal.get(k,0),h//orbit)
    assert len(seen)==h
    data.append((name,h,counts))

# Simplicity implies N_G(C) is proper for every nonidentity cyclic C,
# hence lies in one of the listed maximals. The largest observed local
# normalizer at order k is therefore the largest ambient normalizer.
# It gives the mass of one actual rational class at that order. The
# final mass sum proves there cannot be even one further rational class.
ks = sorted(normal)
phi = {k:sum(gcd(i,k)==1 for i in range(k)) for k in ks}
x = {}
for k in ks:
    assert all(k%j or j in ks for j in range(1,k+1))
    row = {}
    for j in ks:
        if k%j==0:
            row[j],r = divmod(normal[j],k)
            assert not r
    x[k],r = divmod(N-sum(row.get(j,0)*v for j,v in x.items()),row[k])
    assert not r and x[k]==N//normal[k]*phi[k]
assert sum(x.values())==N
print("J1 cyclic columns (order, normalizer, element weight):",
      [(k,normal[k],x[k]) for k in ks])
results = []
for name,h,counts in data:
    marks = {}
    for k in ks:
        marks[k],r = divmod(counts[k]*normal[k],h)
        assert not r
    assert marks[1]==N//h and sum(marks[k]*x[k] for k in ks)==N
    omitted = [(k,x[k]) for k in ks if not marks[k]]
    D = sum(w for _,w in omitted)
    results.append((Fraction(D,N),name,N//h,D))
    print("J1",name,"index",N//h,"omitted",omitted,"D",D,
          "delta",Fraction(D,N),"89|G|-325D",89*N-325*D)
print("J1 minimum:",min(results))
```
