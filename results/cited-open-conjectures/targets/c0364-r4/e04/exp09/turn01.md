```python
from importlib.util import find_spec
from pathlib import Path
from tempfile import mkdtemp
from shutil import which

print("Hilbert-basis tools:",
      {x: which(x) for x in ("normaliz", "4ti2-zsolve", "zsolve")},
      "PyNormaliz:", find_spec("PyNormaliz") is not None, flush=True)

src = r'''
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from time import monotonic

N = 6
BITS = 12

def partitions(w):
    return [t[::-1] for t in combinations_with_replacement(range(w+1), N)]

def fiber(b, q):
    # Coordinates are LR row multiplicities a[r,s], in triangular row order.
    # These are integral additive coordinates for fixed-boundary normalized hives.
    L, U, V = [tuple(q*x for x in p) for p in b]
    widths = tuple(v-l for l,v in zip(L,V))
    assert min(widths) >= 0 and sum(widths) == sum(U) and max(widths) < 1<<BITS
    suffix = [sum(widths[r:]) for r in range(N+1)]
    ans = []
    def visit(r, used, prev, code):
        total = widths[r]
        hi = [min(U[s]-used[s], used[s-1]-used[s] if s else total)
              for s in range(r+1)]
        if sum(hi) < total:
            return
        lo = [max(0, U[s]-used[s]-suffix[r+1]) for s in range(r+1)]
        if any(l>h for l,h in zip(lo,hi)):
            return
        # The lower row's entries <= s must end before the upper row's
        # entries >= s start. The inner shape contributes the offset.
        caps = []
        cap = L[r-1]-L[r] if r else total
        for s in range(r+1):
            caps.append(cap)
            if s < len(prev):
                cap += prev[s]
        row = [0]*(r+1)
        shift = BITS*(r*(r+1)//2)
        def fill(s, left, hleft, lleft, z):
            if s == r+1:
                if left: return
                if r == N-1:
                    ans.append(z)
                else:
                    new = tuple(used[i]+(row[i] if i<=r else 0) for i in range(N))
                    visit(r+1, new, tuple(row), z)
                return
            hleft -= hi[s]
            lleft -= lo[s]
            bot = max(lo[s], left-hleft)
            top = min(hi[s], left-lleft, caps[s]-(total-left))
            for x in range(bot, top+1):
                row[s] = x
                fill(s+1, left-x, hleft, lleft, z+(x<<(shift+BITS*s)))
        fill(0,total,sum(hi),sum(lo),code)
    visit(0,(0,)*N,(),0)
    return tuple(ans)

def unpack(z):
    return tuple(tuple((z>>(BITS*(r*(r+1)//2+s))) % (1<<BITS)
                       for s in range(r+1)) for r in range(N))

@lru_cache(None)
def splits(p):
    # A partition splits additively iff its multiset of columns splits.
    gaps = [p[i]-(p[i+1] if i+1<N else 0) for i in range(N)]
    out = []
    for g in product(*(range(d+1) for d in gaps)):
        a = tuple(sum(g[i:]) for i in range(N))
        c = tuple(x-y for x,y in zip(p,a))
        out.append((a,c,sum(a)))
    return out

def proper_pairs(b, known):
    l,u,v = b
    us = defaultdict(list)
    for u1,u2,s in splits(u):
        us[s].append((u1,u2))
    for v1,v2,sv in splits(v):
        if not v1[0] or not v2[0]: continue
        for l1,l2,sl in splits(l):
            for u1,u2 in us.get(sv-sl, ()):
                a,c = (l1,u1,v1),(l2,u2,v2)
                if a <= c and a in known and c in known:
                    yield a,c

def base_sums(F,q):
    a,b,c = F
    return {i*a+j*b+(q-i-j)*c for i in range(q+1) for j in range(q+1-i)}

def run(W=3, q=2):
    start = monotonic()
    P = partitions(W)
    known = {}
    witness = None
    for w in range(1,W+1):
        stat = Counter()
        atoms_by_base = Counter()
        for v in P:
            if v[0] != w: continue
            sv = sum(v)
            by_size = defaultdict(list)
            for p in P:
                if p[-1]==0 and all(x<=y for x,y in zip(p,v)):
                    by_size[sum(p)].append(p)
            for sl,ls in by_size.items():
                for l in ls:
                    for u in by_size.get(sv-sl, ()):
                        b = (l,u,v)
                        F = tuple(sorted(fiber(b,1)))
                        if not F: continue  # saturation
                        Z = frozenset(fiber(b,q))
                        assert all(q*a in Z for a in F)
                        known[b] = Z
                        stat["boundaries"] += 1
                        stat["scaled_hives"] += len(Z)
                        G = set(Z)
                        for a,c in proper_pairs(b,known):
                            if not G: break
                            G.difference_update(x+y for x in known[a] for y in known[c])
                        stat["Hilbert_generators"] += len(G)
                        atoms_by_base[len(F)] += len(G)
                        if len(F)!=3 or F[0]+F[2]==2*F[1]: continue
                        S = base_sums(F,q)
                        assert len(S)==(q+1)*(q+2)//2 and S<=Z
                        stat["noncollinear_base3_boundaries"] += 1
                        stat["generators_tested_at_base3"] += len(G)
                        stat["generator_misses"] += len(G-S)
                        if G and witness is None:
                            witness = (b, len(Z), len(G), [unpack(x) for x in F])
                        if Z-S:
                            z = min(Z-S)
                            print("COUNTEREXAMPLE", "q",q,"boundary",b,
                                  "base rows",[unpack(x) for x in F],
                                  "extra rows",unpack(z),"scaled count",len(Z),
                                  "extra is generator",z in G,flush=True)
                            return
        print("q",q,"outer width",w,dict(stat),
              "generators by base count",dict(sorted(atoms_by_base.items())),
              "seconds",round(monotonic()-start,2),flush=True)
    print("first tested base-three generator boundary:",witness,flush=True)
'''
p = Path(mkdtemp(prefix="ktt-hilbert-")) / "rank6.py"
p.write_text(src)
print("reusable module:", p, flush=True)
exec(compile(src, str(p), "exec"))
# Positive additive grading nu_1: both summands of any nontrivial
# decomposition have smaller width. Thus the reported generators are
# genuine generators of the full semigroup, not artifacts of truncation.
# Removing lambda_6 and mu_6 only strips determinant summands.
run(W=3, q=2)
```
