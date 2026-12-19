```python
from itertools import combinations_with_replacement
from collections import Counter
import base64, hashlib, zlib

blob = zlib.decompress(base64.b85decode(
    "c-muUWME`sW?|((rP&}fD;ozBRGbMa&I08_Xf{r$J_yaq4yIXH*#Iz30Ui"))
assert hashlib.sha256(blob).hexdigest() == "29ad231ae64f8e26f187e576384b5780842bc95401b54a9dede84ac191c7f45c"
records = [tuple(blob[i:i+8]) for i in range(0,len(blob),8)]
assert len(records) == len(set(records)) == 11

def mask(xs):
    return sum(1 << x for x in set(xs))

def submasks(b):
    h = b
    while True:
        yield h
        if not h:
            return
        h = (h-1) & b

def anchored(n,delta,D):
    shifts = [mask((x+t)%n for x in D) for t in range(n)]
    blocks = set(shifts)
    pair = 1 | (1 << delta)
    candidates = set(h for b in blocks if b & pair == pair for h in submasks(b))
    raw = {h for h in candidates if sum(h & ~b == 0 for b in shifts) >= 3}
    eligible = {h for h in candidates if not h or sum(h & ~b == 0 for b in blocks) >= 3}
    return blocks,raw,eligible

def span(vectors):
    S = {0}
    for v in vectors:
        S |= {s ^ v for s in S}
    return S

def certificate(n,D):
    B = tuple(sorted(set(range(n))-set(D)))
    k = len(B)
    traces = [tuple((x+t)%n for x in B) for t in range(n)]
    col = [0]*n
    for i,x in enumerate(B):
        col[x] = 1 << i
    def fill():
        if 0 not in col:
            return True
        x = col.index(0)
        for v in range(1,1<<k):
            col[x] = v
            if all(len(span(L)) == 1 << len(L) for T in traces if x in T
                   for L in [[col[y] for y in T if col[y]]]) and fill():
                return True
        col[x] = 0
        return False
    assert fill()
    rows = [mask(i for i,v in enumerate(col) if v >> j & 1) for j in range(k)]
    C = span(rows)
    assert len(C) == 1 << k
    assert all(w & mask(T) for w in C if w for T in traces)
    return B,tuple(rows),C

print("Finite residuals: n delta D |eligible| |occupied code cosets| B binary-row-masks")
for n,delta,*D in records:
    blocks,raw,E = anchored(n,delta,D)
    assert len(E)>64
    B,rows,C = certificate(n,D)
    cosets = {min(h ^ w for w in C) for h in E}
    assert (1 << n)//len(C) == 64
    # Check the claimed obstruction directly against every translated D.
    assert all(w & ~b for w in C if w for b in blocks)
    canonical = list(submasks(mask(D)))
    assert len(canonical)==64 and all(
        any((h|j) & ~b == 0 for b in blocks)
        for i,h in enumerate(canonical) for j in canonical[i:])
    print(n,delta,tuple(D),len(E),len(cosets),B,rows)

print("Positive-dimensional residuals: template D raw-shift-count distinct-block-count pattern-hash")
triples = list(combinations_with_replacement(range(6),3))
def pattern(values):
    labels = {}
    return bytes(labels.setdefault(v,len(labels)) for v in values)

patterns = set()
for typ,offsets in [("3+2+1",(0,1,2)),("3-cycle",(0,1,2)),("3-cycle",(0,2,1))]:
    # First coset is {0,delta,2delta}; second is u plus that coset.
    # Labelled points are (coefficient of u, coefficient of delta), ord(delta)=3.
    form = [(0,i) for i in range(3)] + [(1,i) for i in offsets]
    D = tuple(3*a+13*b for a,b in form)
    generic = pattern((sum(form[i][0] for i in T),sum(form[i][1] for i in T)%3)
                      for T in triples)
    realized = pattern(sum(D[i] for i in T)%39 for T in triples)
    assert generic == realized
    blocks,raw,E = anchored(39,13,D)
    assert len(raw) == 120 and E == {0}
    assert (typ,generic) not in patterns
    patterns.add((typ,generic))
    print(typ,D,len(raw),len(E),hashlib.sha256(generic).hexdigest()[:16])

print("positive-dimensional pattern counts",sum((6270,4457,3174,3291,6731)),
      "bounded-order parameter rows",sum((236709,519969,293281,45600,120148)),
      "over-64 rows",sum((17,38,18,8,0)))
```
