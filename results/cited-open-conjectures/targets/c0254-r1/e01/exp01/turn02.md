```python
from itertools import combinations_with_replacement
from collections import Counter

# Inclusion-minimal full tables from turn 1; each discarded table contains one.
raw = """
s0 40030000002006003001000a0000020004006001002800c0060
s17 4003000800c006003000c00e0020018004006006003800c0060
s16 60030004006006003000c00e004003000c006006003800c0060
s1 6003001000c006003001800e001001800c006003003800c0060
g82 2001800400600e007800c00e004003000800c006003800e00f0
g137 2007001000c003007801800e0010018008007003003801800f0
g272 6003000c00600e007000c006006003000c006006003000e0070
g33 6007001800c006007001800c003001800c007003001800c0070
g273 c006000c00600e007000c0060060030006003006003000e0070
g49 c007001800c00c007001800c003001800600700300180060070
g4690 20018006003006003800e00f00c006000800c00e007800c00e0
g266 2003000c00600e007001c00e0060030008006007003800e0070
g10377 2003003001c003003803001e001801c008006001803c01800e0
g42 2007001800e006007001800e0030038008007003003800c0070
g66 3001800800600b007801c00e002003001800c007003801a00f0
m0 30038008006007007801800e002003001800e003003801c00f0
g136 3005800800e003007801800e002003801800d003003801800f0
g305 c006001c00e00c006001c00e007003800600300700380060030
g4674 30018006003007003801600f00c006001800c00d007801c00e0
g10376 3003803001a003003803001e001802c01800e001803c01800e0
g4946 3001800600300f007800e00700c006001800c00e007001e00f0
g202 3003800800600700b801801f002003001800e003007c01c00e8
g10409 3007803001c003007803001c001801c01800f001801c01800f0
g2256 2007000c00e00f007802c01e0060038008007006803c01e00f0
g705 2007801800d00e007801c00f003005800800f007007800e00f0
g1604 7003800a007007003800e00f00a007001c00e00e007801c00e0
g3204 7003802801c007003803801e002801c01c00e003803c01c00e0
g15050 1c03e01c00f007c07e03c01f007007807003e007807c07c03f0
"""
tables = {name:int(h,16) for name,h in (line.split() for line in raw.splitlines() if line)}
def cell(t,s,r):
    return tuple(2*j-12 for j in range(13) if t >> ((4*s+r)*13+j) & 1)
for t in tables.values():
    for s in range(4):
        for r in range(4):
            assert cell(t,s,r) == tuple(-d for d in reversed(cell(t,s^2,r^2)))
assert len(tables)==28

# An arm profile is (O,E): full attainable arm sums with a black parent
# and an opposite/equal first vertex. A white parent negates both sets.
# For an equal bridge both ends must reserve their same-neighbor slot.
trans = {
    name: tuple(tuple((same_out, 2*right_color-1, d)
                      for right_color in (0,1) for same_out in (0,1)
                      for d in cell(t,3*same_in,2*right_color+same_out))
                for same_in in (0,1))
    for name,t in tables.items()
}
seed = (frozenset({-1}), frozenset())
def prepend(name, p):
    return tuple(frozenset(d+sgn*x for e,sgn,d in row for x in p[e])
                 for row in trans[name])
def hub(a,b,c):
    return {1+x+y+z for i,j,k in ((0,0,0),(1,0,0),(0,1,0),(0,0,1))
            for x in a[i] for y in b[j] for z in c[k]}
assert hub(seed,seed,seed) == {-2}
def le(p,q):
    return p[0]<=q[0] and p[1]<=q[1]
def minimal(candidates):
    kept = {}
    for p in sorted(candidates, key=lambda a:len(a[0])+len(a[1])):
        if not any(le(q,p) for q in kept):
            kept[p] = candidates[p]
    return kept
def display(p):
    return tuple(tuple(sorted(row)) for row in p)
def scan(basis):
    hist = Counter()
    for a,b,c in combinations_with_replacement(basis,3):
        h = hub(a,b,c)
        key = tuple(sorted(h & {-2,0,2}))
        hist[key] += 1
        if not key:
            print("FAILING WORDS, hub outward:",basis[a],basis[b],basis[c])
            print("full arm profiles:",display(a),display(b),display(c))
            print("full hub support:", sorted(h))
            return False
    print("basis triple target intersections:",sorted(hist.items()))
    return True

# Prepending and hub composition are monotone under coordinatewise
# inclusion. A closed basis covers arbitrary sequences at every length,
# even when the mask changes from tile to tile. No weight cutoff is used.
basis = {seed:()}
for depth in range(1,21):
    candidates = dict(basis)
    for p,word in basis.items():
        for name in tables:
            q = prepend(name,p)
            candidates.setdefault(q,(name,)+word)
    new = minimal(candidates)
    print("depth",depth,"distinct candidates",len(candidates),"minimal",len(new),
          "max absolute sum before dominance",
          max(abs(x) for p in candidates for row in p for x in row))
    if len(new)<=60 and not scan(new):
        break
    if new.keys()==basis.keys():
        print("CLOSED: every minimal tile applied to every basis profile dominates a basis profile.")
        for p,word in new.items():
            print("basis",word,display(p))
        if len(new)>60:
            scan(new)
        break
    basis = new
    if len(basis)>500:
        print("stopping after complete depth",depth)
        break
```
