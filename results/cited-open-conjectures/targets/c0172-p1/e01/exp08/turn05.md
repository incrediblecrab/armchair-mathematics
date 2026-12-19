```python
from functools import cache
from itertools import combinations

C = range(4)
T = list(combinations(range(4), 3))
B = [(p, 2+i, 2+(i+1)%5) for p in (0, 1) for i in range(5)]

def mask(colors):
    m = 0
    for t in colors:
        m |= 1 << t
    return m

# Enumerate all (strict-interior color mask, capped neighbor count) pairs
# permitted by a child's guarantee at one corner. Allow independent choices
# at different corners: this overapproximation makes the verification universal.
@cache
def child_rows(side_colors, request):
    rows = []
    for m in range(16):
        for d in range(4):
            if (m == 0) != (d == 0) or min(3, m.bit_count()) > d:
                continue
            if ((m | side_colors).bit_count() >= 3 or
                    (request >= 0 and m & (1 << request))):
                rows.append((m, d))
    return tuple(rows)

@cache
def join(rows, child):
    return tuple(sorted({(m | n, min(3, d+e)) for m,d in rows for n,e in child}))

def verify(name, faces, deleted, root, texts):
    F = [tuple(v for v in f if v != deleted) for f in faces]
    V = sorted(set().union(*F))
    P = () if root else F[0]
    slots = F if root else F[1:]
    N = {v: set() for v in V}
    for f in F:
        for x,y in combinations(f, 2):
            N[x].add(y)
            N[y].add(x)

    hits = []
    for text in texts.split():
        cols, rq = text.split('/')
        c = dict(zip(V, map(int, cols), strict=True))
        assert not P or tuple(c[v] for v in P) == tuple(range(len(P)))
        requests = iter(rq.replace('-', ''))
        effects = []
        for f in slots:
            r = -1
            if len(f) == 2:
                ch = next(requests)
                r = -1 if ch == '.' else int(ch)
            fc = {c[v] for v in f}
            if len(fc) != len(f) or (len(f) == 2 and (r < 0 or r in fc)):
                effects.append(None)
            else:
                effects.append([(v, child_rows(mask(c[w] for w in f if w != v), r))
                                for v in f])
        assert next(requests, None) is None

        # No side edges from a child enter the counts. Base atom edges are
        # partitioned into neighbors in P and neighbors outside P, exactly once.
        base, sides = {}, {}
        for v in V:
            out = N[v] - set(P)
            side = N[v] & set(P)
            base[v] = ((mask(c[w] for w in out), min(3,len(out))),)
            sides[v] = (mask(c[w] for w in side), len(side))

        ok = set()
        for s in range(1 << len(slots)):
            rows = base.copy()
            for i, effect in enumerate(effects):
                if not (s >> i) & 1:
                    continue
                if effect is None:
                    break
                for v, child in effect:
                    rows[v] = join(rows[v], child)
            else:
                for v in V:
                    a,b = sides[v]
                    if v in P:
                        # Intact port: see three. Punctured port: see three
                        # or have the prescribed color 2 strictly inside.
                        good = all((m|a).bit_count() >= 3 or (len(P)==2 and m & 4)
                                   for m,d in rows[v])
                    else:
                        good = all((m|a).bit_count() >= min(3,d+b) for m,d in rows[v])
                    if not good:
                        break
                else:
                    ok.add(s)
        hits.append(ok)
    union = set()
    first = []
    for h in hits:
        first.append(len(h-union))
        union.update(h)
    total = 1 << len(slots)
    print(name, "individual coverage", list(map(len,hits)), "first-hit counts", first,
          "covered/total", (len(union), total), flush=True)
    assert len(union) == total

verify("T intact port", T,None,False,"0123/-")
verify("B intact port", B,None,False,"0012313/- 0012133/- 0012233/-")
verify("T punctured port", T,0,False,"012/33")
verify("T punctured root", T,0,True,"012/333")
verify("B pole punctured port", B,0,False,"201031/2102")
verify("B pole punctured root", B,0,True,"012123/33300 012213/0.022 012231/0.00.")
verify("B rim punctured port", B,2,False,"031212/100 011231/2..")
verify("B rim punctured root", B,2,True,"012323/1100 010232/.120 011231/22..")
```
