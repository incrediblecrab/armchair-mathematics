```python
from functools import cache
from itertools import product
from math import comb

# A byte per degree, little endian. All coefficients are at most 19.
def pack(h):
    return int.from_bytes(bytes(h), "little")

def coeff(h, i):
    return (h >> (8*i)) & 255

def unpack(h):
    return tuple(h.to_bytes(9, "little"))

GUARD = pack([128]*9)

def le(a, b):
    # No inter-byte borrow: each digit of 128+b-a is in [109,147].
    return ((GUARD + b - a) & GUARD) == GUARD

@cache
def mac(n, i):
    ans = 0
    for j in range(i, 0, -1):
        if not n:
            break
        t = j
        while comb(t+1, j) <= n:
            t += 1
        n -= comb(t, j)
        ans += comb(t+1, j+1)
    assert n == 0
    return ans

types = [(v,q) for v in range(5) for q in range(min(v,2)+1)]
U, E = {}, {}

for v,q in types:
    u = [1]
    for d in [2]*q + [3]*(v-q):
        u = [sum(u[j] for j in range(max(0,i-d+1), min(i+1,len(u))))
             for i in range(len(u)+d-1)]
    U[v,q] = tuple(u)
    s = len(u)-1
    maxdeg = 2 if q == v else 3

    # Truncate the ideal through i+1. If i+1 >= maxdeg, the truncation
    # still contains the CI, so is Artinian. Equality at a positive h_i
    # would persist by Gotzmann, a contradiction. This includes i=2 for cubics.
    def cap(i, n):
        if n == 0:
            return 0
        if i == 0:
            return v
        return mac(n,i) - int(i+1 >= maxdeg)

    caps = [[cap(i,n) for n in range(u[i]+1)] for i in range(s+1)]
    out = set()

    def extend(i, prev, h):
        if i == s+1:
            out.add(h)
            return
        hi = u[i] if i == 0 else min(u[i], caps[i-1][prev])
        for x in range(hi+1):
            # In the CI the annihilator quotient has vector U-reverse(h),
            # by the perfect pairing. Impose its growth in reverse as we go.
            if i and u[i-1]-prev > caps[s-i][u[i]-x]:
                continue
            extend(i+1, x, h | (x << (8*i)))

    extend(0, 0, 0)
    E[v,q] = out

def link(h, key):
    u = U[key]
    return pack(u) - int.from_bytes(h.to_bytes(len(u),"little"),"big")

print("initial |E(4,0)|:", len(E[4,0]), flush=True)

def sweep(splits):
    removed = 0
    for v,q in types:
        key = v,q
        old = E[key]
        if v:
            # Modding out a linear form drops quadratic height by at most 1.
            hyper = E[v-1,max(0,q-1)]
            B = [b for b in hyper if coeff(b,0)==1 and coeff(b,1)==v-1]
            Q = E[v,max(1,q)]
            n2 = comb(v+1,2)
        new = set()
        for h in old:
            if link(h,key) not in old:
                continue
            if q and h not in E[v,q-1]:
                continue
            w = coeff(h,1)
            if w < v:
                # After killing v-w linears, the original quadratic ideal
                # has height >= q-(v-w). Cubics are still base-point free,
                # so they complete the surviving regular quadrics to a CI.
                if h not in E[w,max(0,q-v+w)]:
                    continue
            if not v or w != v:
                new.add(h)
                continue
            p = n2-coeff(h,2)
            if p and not q and h not in E[v,1]:
                continue
            if not splits:
                new.add(h)
                continue
            # A stronger CI type must pass the same product tests with
            # at least as restrictive child types. Its own link is different;
            # the link in the current type was checked above, not skipped.
            if q < min(2,v) and h in E[v,q+1]:
                new.add(h)
                continue

            def forward(C):
                # h=b+z*c, b=R/(I,L), c=R/(I:L).
                # L is nonzero in the polynomial ring and w=v.
                pairs = []
                for b in B:
                    c = (h-b) >> 8
                    if c in C and le(c,h):
                        pairs.append((b,c))
                return pairs

            # If no coprime pair exists among p>=2 independent quadrics,
            # they have a common L: fix one quadric and use that its finitely
            # many factor-divisibility subspaces cannot cover I_2 unless
            # one covers it all. The p independent cofactors lie in I:L.
            common = p>=2 and not (v>=2 and h in E[v,2])
            if common and p>v:
                continue

            # The LM and LQ loci have dimensions 2v-2 and v+n2-2:
            # multiplication is projective with finite fibers (factorization).
            # A linear system of codimension at most this dimension meets it.
            if common or coeff(h,2)<=2*v-2:
                bc = forward(hyper)
                small = E[v-p,max(0,q-p)] if common else None
                if not any((not common or c in small) and
                           any(le(c,e) and le(g,b) for e,g in bc)
                           for b,c in bc):
                    continue

            if coeff(h,3)<=v+n2-2:
                # LQ in I: I+(Q) is contained in I:L, and I+(L) in I:Q.
                # Thus c<=e and g<=b, with h=b+z*c=e+z^2*g. Both c,e
                # contain a nonzero quadric in their ideals; both b,g kill L.
                # All four ideals contain I and retain its base-point-free cubics.
                bc = forward(Q)
                if not bc:
                    continue
                ok = False
                for g in hyper:
                    e = h-(g<<16)
                    if e in Q and le(g,h) and any(le(c,e) and le(g,b)
                                                   for b,c in bc):
                        ok = True
                        break
                if not ok:
                    continue
            new.add(h)
        removed += len(old)-len(new)
        E[key] = new
    return removed

for splits in [False, True]:
    counts = []
    while True:
        n = sweep(splits)
        counts.append(len(E[4,0]))
        if n == 0:
            break
    print("split tests", splits, "|E(4,0)| by sweep:", counts, flush=True)

# Positive controls independent of the sieve: directly construct downsets
# in each power box whose homogeneous slices are lex-initial (ascending).
# Every such downset is an explicit monomial quotient, not conjectural.
def monomial_controls(v,q):
    box = list(product(*([range(2)]*q + [range(3)]*(v-q))))
    layers = [[x for x in box if sum(x)==i] for i in range(2*v-q+1)]
    limits = []
    for i in range(1,len(layers)):
        rank = {x:j+1 for j,x in enumerate(layers[i-1])}
        needs = []
        for x in layers[i]:
            needs.append(max(rank[x[:j]+(t-1,)+x[j+1:]]
                             for j,t in enumerate(x) if t))
        limits.append([next((j for j,n in enumerate(needs) if n>a),len(needs))
                       for a in range(len(layers[i-1])+1)])
    vectors = {0}
    def add(i,a,h):
        if i==len(layers):
            vectors.add(h)
            return
        for b in range(limits[i-1][a]+1):
            add(i+1,b,h+(b<<(8*i)))
    add(1,1,1)
    return vectors

for key in types:
    mono = monomial_controls(*key)
    missing = mono-E[key]
    print("type",key,"survive",len(E[key]),"explicit monomial controls",
          len(mono),"missing",len(missing))
    if missing:
        print("first wrongly excluded:",unpack(min(missing)))
        raise AssertionError(key)

om = sorted((x for x in product(range(4), repeat=5)
             if sum(x)==3 and 3 not in x[1:4]), reverse=True)
assert len(om)==32
target = [81-sum(x[j]*3**(3-j) for j in range(4)) for x in om]
rows = [(sum(a),sum(a[5:]),a) for h in E[4,0] for a in [unpack(h)]]
winners = [min(row for row in rows if row[1]>=k) for k in range(32)]
mins = [row[0] for row in winners]
print("at-least-k minima:",mins)
print("81-H' from direct Omega':",target)
print("first mismatch:", next(((k,om[k],target[k],winners[k]) for k in range(32)
                               if mins[k]!=target[k]),None))
print("controls (L,t cutoff,count):",
      [(L,k,sum(n==L and t>=k for n,t,a in rows)) for L,k in [(35,5),(41,6)]])

# Check actual grid witnesses independently for all k, including k=0,31.
# In the CI x_i^3=0, the linked downset consists of the reflections of
# the omitted exponents, so its tail counts omissions in degrees <=3.
box = list(product(range(3),repeat=4))
omissions = [x[:4] for x in om[1:]]
for k in range(32):
    cut = [x for x in box if any(all(b<=a for b,a in zip(y,x))
                                 for y in omissions[:k])]
    a = tuple(sum(8-sum(x)==i for x in cut) for i in range(9))
    assert pack(a) in E[4,0] and len(cut)==target[k] and sum(a[5:])==k
print("all 32 lex grid witnesses verified")
```
