```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
from math import comb

# Bridge m=3,4,5,6 to ONE finite packing lemma. There are n=46-2m
# distinct leftover parities O. In a four-free lift the m divided labels
# B are distinct. Reserve s independent directions R in span(B-B),
# where s=1,1,2,2 respectively. First take b=3-s parallel gadgets
# whose directions span U disjoint from R. F=U+R is then a 3-space.
# Exactly 30 or 32 distinct sites remain. We need three further parallel
# gadgets independent modulo F, with an affine frame left untouched.

for m in range(3,7):
    n = 46-2*m
    s = (m-1)//2
    b = 3-s
    threshold = 4*b+2
    # At most one hyperplane cut has minority <= threshold: the two
    # majority hyperplanes of distinct cuts meet in only 16 sites.
    assert n > 16+2*threshold
    assert (m-1).bit_length() >= s
    # If such a cut exists, choose U inside its 5-dimensional direction
    # space K, disjoint from R, and take both pairs of every gadget in
    # the majority. In a 32-site flat, A sites realize every direction
    # in at least A-16 disjoint edges. Otherwise use the whole cube.
    majority_edges = n-threshold-4*(b-1)-16
    global_edges = n-4*(b-1)-32
    assert min(majority_edges,global_edges) >= 2 and 5 >= s+b
    assert n-4*b in (30,32)
    print("m,n,s,preliminary gadgets,unique-cut threshold,"
          "minimum available edges (majority,global),residual:",
          (m,n,s,b,threshold,majority_edges,global_edges,n-4*b))

# Every other cut retains >=3 points per side. The protected cut
# retains its entire minority and a nonempty majority. Its only possible
# size below 3 is m=6, minority=2. If span(B-B) is contained in K,
# this is precisely turn 12's settled thin case. Otherwise choose R
# with a vector outside K; this thin cut is NOT a cut of V/F.
# Thus O' still spans V affinely and all its quotient cuts are thick.

N = 8
def extend(span,x):
    return span | sum(1 << (u^x) for u in range(N) if span >> u & 1)

edges = {v: [(x,x^v) for x in range(N) if x < (x^v)] for v in range(1,N)}

@lru_cache(maxsize=180000)
def win(p,span):
    if span == 255:
        return True
    opts = []
    for v,es in edges.items():
        if span >> v & 1:
            continue
        active = sorted(((p[x]*p[y],x,y) for x,y in es if p[x]*p[y]),reverse=True)
        total = sum(e[0] for e in active)
        if total > 8:
            opts.append((total,v,active))
    if span.bit_count() == 4:
        return bool(opts)
    for _,v,active in sorted(opts,reverse=True):
        sp = extend(span,v)
        for k in range(1,len(active)+1):
            for es in combinations(active,k):
                if sum(e[0] for e in es) <= 8:
                    continue
                # Pigeonhole in the eight lifts of v. Repeated actual
                # differences are automatically index-disjoint. Demand
                # success for EVERY possible column footprint of a collision.
                good = True
                for i,(_,x,y) in enumerate(es):
                    for _,z,w in es[i:]:
                        if x == z and min(p[x],p[y]) < 2:
                            continue
                        q = list(p)
                        for j in (x,y,z,w):
                            q[j] -= 1
                        if not win(tuple(q),sp):
                            good = False
                            break
                    if not good:
                        break
                if good:
                    return True
    return False

def certify(p,order):
    cols = [i for i in order if p[i]]
    origin = cols[0]
    def rec(i,h,span,left):
        if i == len(cols):
            return win(tuple(left),1)
        x = cols[i]
        k = p[x]
        v = x^origin
        inc = int(i==0 or not (span >> v & 1))
        # Reserve a frame incrementally. h is the dimension in the
        # inner 3-space already spanned. Charge every possible increment.
        for hh in range(max(h,(k-1).bit_length()),min(3,h+k-inc)+1):
            left[x] = k-inc-hh+h
            if not rec(i+1,hh,extend(span,v),left):
                left[x] = k
                return False
        left[x] = k
        return True
    return rec(0,0,1,list(p))

geom = [(0,1,2)+a for a in permutations(range(3,8))
        if next(x for x in a if x != 3)==4]
cuts = [tuple(x for x in range(8) if (x&v).bit_count()%2) for v in range(1,8)]
assert len(geom) == 30
for n in (30,32):
    stats = Counter()
    failures = []
    for asc in combinations_with_replacement(range(9),8):
        if sum(asc) != n:
            continue
        seen = set()
        for g in geom:
            pp = [0]*8
            for x,k in zip(g,reversed(asc)):
                pp[x] = k
            p = tuple(pp)
            if p in seen:
                continue
            seen.add(p)
            a = min(min(b,n-b) for C in cuts for b in [sum(p[x] for x in C)])
            if a < 3:
                stats["thin"] += 1
            elif any(certify(p,g[i:]+g[:i]) for i in range(8)):
                stats["certified"] += 1
            else:
                failures.append(p)
    print("residual",n,"column tables",dict(stats),"thick failures",len(failures),
          "first",failures[:1],flush=True)
    assert not failures

# The three new directions are independent modulo F. Together with U
# their span is complementary to R. Project B modulo this span: it
# affinely spans dimension s, with m>=2s+1 indices. So s disjoint
# whole-pair switches can supply the last s directions. The determinant
# orientation argument gives six independent even corrections. All
# gadgets together select 12 terms. The remaining O contains its
# preserved affine frame and >=18 sites, so six ordinary choices set
# any parity (an independent matching). This realizes T at length 18.
print("m=3..6: all four-free lifts excluded, using the previously checked "
      "m=6 thin-cut case only when the two-point cut contains span(B-B) "
      "in its direction space.")
```
