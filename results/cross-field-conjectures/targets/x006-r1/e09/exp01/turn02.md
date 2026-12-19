```python
from pathlib import Path
import collections, functools, hashlib, itertools, pickle, shutil, struct, sys, time

work = Path("/tmp/tprop3_1njtw1ie")
sys.path.insert(0, str(work))
from closure import Page
print("native compiler:", shutil.which("g++") or shutil.which("clang++"), flush=True)

def verify322():
    B = (3, 2, 2)
    W, F, G, g, k, status = pickle.loads((work/"checkpoint322.pkl").read_bytes())
    assert status == "closed" and g == len(G) and k == 0
    C = list(itertools.product(range(4), range(3), range(3)))
    C += [tuple(-a for a in c) for c in C[1:]]
    ci = {c:j for j,c in enumerate(C)}
    swap = [ci[a,c,b] for a,b,c in C]
    wi = {w:j for j,w in enumerate(W)}
    assert len(wi) == len(W)
    def split(x):
        return x % 2**48, (x >> 48) % 2**32, x >> 80
    def join(a,b,c):
        return a | (b << 48) | (c << 80)
    reached = set()
    for j in G:
        j2 = wi[tuple(swap[h] for h in W[j])]
        assert set(F[j2]) == {join(a,c,b) for a,b,c in map(split,F[j])}
        reached.update((j,j2))
    assert len(reached) == len(F)
    assert W[0] == () and F[0] == (int.from_bytes(b"\x40"*14,"little"),)
    assert all(f for f in F)

    @functools.lru_cache(None)
    def row(x, b, tag, owned):
        old = x.to_bytes(2*b, "little")
        new = []
        for h in range(b):
            d, q = old[2*h]-64, old[2*h+1]-64
            assert d-q in (0,3) and q <= 0
            v = (tag > h) - (tag < -h)
            repair = max((d-q)//3, -v if owned else v)
            d += v - 3*owned*v
            q = d - 3*repair
            if q > 0:
                return None
            new.extend((64+d,64+q))
        return int.from_bytes(bytes(new), "little")

    pages = []
    for lo in range(0,len(F),48):
        group = F[lo:lo+48]
        page = Page(group,14)
        markers, p = {}, 0
        for j,f in enumerate(group,lo):
            p += len(f)
            markers[p] = j
            p += 1
        pages.append((page,markers))

    guard = int.from_bytes(b"\x80"*14, "little")
    zstate = F[0][0]
    def target(X):
        if any(((zstate+guard-x)&guard)==guard for x in X):
            return 0
        for page,markers in pages:
            bits = 0
            for x in X:
                bits |= page.orthant(x)
            good = (bits+page.low)&page.high
            if good:
                return markers[(good & -good).bit_length()-1]
        raise AssertionError("uncovered exact transition")

    # A separate dominance check on every selected target, with no page arithmetic.
    @functools.lru_cache(maxsize=250000)
    def below(a,b):
        if a==b:
            return True
        return all(x<=y for x,y in zip(a.to_bytes(14,"little"),b.to_bytes(14,"little")))

    digest = hashlib.sha256()
    edges = witnesses = 0
    tic = time.monotonic()
    for j in G:
        S = tuple(map(split,F[j]))
        for ca,cb,cc in C:
            X = set()
            for a,b,c in S:
                a0,a1 = row(a,3,ca,0),row(a,3,ca,1)
                b0,b1 = row(b,2,cb,0),row(b,2,cb,1)
                c0,c1 = row(c,2,cc,0),row(c,2,cc,1)
                for u,v,w in ((a1,b0,c0),(a0,b1,c0),(a0,b0,c1)):
                    if u is not None and v is not None and w is not None:
                        X.add(join(u,v,w))
            t = target(X)
            for y in F[t]:
                assert any(below(x,y) for x in X)
            edges += 1
            witnesses += len(F[t])
            digest.update(struct.pack("<H",t))
    Page.orthant.cache_clear()
    print("322 verified",edges,"generator edges,",len(F)*len(C),
          "labeled edges by symmetry,",witnesses,"individual target-state witnesses;",
          "target-id SHA256",digest.hexdigest(),"seconds",round(time.monotonic()-tic,1),flush=True)

verify322()
```
