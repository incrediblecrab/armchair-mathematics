```python
from functools import lru_cache
from collections import Counter
from pathlib import Path
import tempfile, shutil, time, json

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="lookup-cuts-"))
E = (1, 1, 1, 1)
letters = "abcd"

# Coordinates of w^{-1} rho on the four simple coroots, starting at rho.
# Right multiplication by s is a descent precisely when coordinate s is negative.
def step(p, s):
    a,b,c,d = p
    if s == 0: return (-a,b+2*a,c,d)
    if s == 1: return (a+b,-b,c+b,d+b)
    if s == 2: return (a,b+2*c,-c,d)
    return (a,b+2*d,c,-d)

@lru_cache(maxsize=160000)
def value(w):
    return step(value(w[:-1]), w[-1]) if w else E

@lru_cache(maxsize=160000)
def reduced_value(w):
    if not w: return E
    p = reduced_value(w[:-1])
    return step(p,w[-1]) if p is not None and p[w[-1]] > 0 else None

@lru_cache(None)
def lifts(p):
    if p == E: return {E:b""}
    out = {}
    for s in range(3):
        if p[s] >= 0: continue
        for u,w in lifts(step(p,s)).items():
            for r in ((2,3) if s == 2 else (s,)):
                assert u[r] > 0
                out.setdefault(step(u,r), w+bytes([r]))
    return out

def graph(w):
    words = {E:b""}
    for s in w:
        words.update({step(p,s):r+bytes([s]) for p,r in words.items() if p[s]>0})
    up = {p:[] for p in words}
    cover = {p:[] for p in words}
    for p,r in words.items():
        down = [value(r[:i]+r[i+1:]) for i in range(len(r))]
        assert len(set(down)) == len(r)
        for u in down:
            up[u].append(p)
            if len(words[u])+1 == len(r): cover[u].append(p)
    q = {p:len(r)+len(up[p])-len(w) for p,r in words.items()}
    assert min(q.values()) == 0
    above = set()
    for p in sorted(words, key=lambda p:-len(words[p])):
        if any(q[y] or y in above for y in cover[p]): above.add(p)
    return words, up, cover, q, above

def txt(w): return "".join(letters[s] for s in w)
def enc(w): return bytes(letters.index(s) for s in w)
def coatoms(w):
    for i in range(len(w)):
        r = w[:i]+w[i+1:]
        p = reduced_value(r)
        if p is not None: yield p,r

data = []
small = {}
print("workspace", work, "compiler", shutil.which("c++") or shutil.which("g++"), flush=True)
for k in range(2,7):
    parents = {}
    for f,(block,end) in enumerate([("babc","bab"),("bcba","bcb")]):
        w = enc(block*k+end)
        words,up,cover,q,above = graph(w)
        near = [p for p in above if not q[p] and not any(q[y] for y in cover[p])]
        assert all(any(q[y] for y in up[p]) for p in near)
        lifted_bases = {u:r for p in near for u,r in lifts(p).items()}
        hs = {u:r for u,r in lifts(value(w)).items() if 2 in r and 3 in r}
        parents.update(hs)
        data.append(dict(k=k,f=f,parents=sorted(map(txt,hs.values())),
                         bases=sorted(map(txt,lifted_bases.values())),
                         folded=sorted(txt(words[p]) for p in near)))
    layer = parents
    counts = []
    for j in (1,2,3):
        nxt = {}
        for w in layer.values():
            for p,r in coatoms(w): nxt.setdefault(p,r)
        counts.append((len(nxt),sum(len(set(r))==4 for r in nxt.values())))
        if k == 2: small[j] = list(nxt.values())
        layer = nxt
    print("k",k,"parents",len(parents),"folded near misses",
          [len(z["folded"]) for z in data[-2:]],"cuts (all,full support)",counts,
          "seconds",round(time.monotonic()-start,1),flush=True)

(work/"families.json").write_text(json.dumps(data))
assert sum(len(z["parents"]) for z in data)==352
assert sum(len(z["folded"]) for z in data)==36

# First exact cut scan, including the smaller-support cuts as a control.
for j,ws in small.items():
    n = Counter()
    for w in ws:
        words,up,cover,q,above = graph(w)
        n["tops"] += 1
        n["pairs"] += len(words)
        for x in above:
            if q[x]: continue
            n["zero_below_positive"] += 1
            if any(q[y] for y in cover[x]): n["positive_cover"] += 1
            elif any(q[y] for y in up[x]): n["noncover_only"] += 1
            else:
                print("HIT k=2",txt(w),txt(words[x]),flush=True)
                n["fail"] += 1
    print("direct k=2 depth",j,dict(n),flush=True)
print("family index",work/"families.json","elapsed",round(time.monotonic()-start,1))
```
