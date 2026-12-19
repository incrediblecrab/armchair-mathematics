```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="p8-joint-", dir="."))
source = r'''
from itertools import combinations, product
from functools import lru_cache

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def seed(m):
    g = [0]*12
    def edge(a,b):
        g[a] |= 1<<b
        g[b] |= 1<<a
    for i in range(6):
        edge(i,i+1)
    for i in range(5):
        edge(i,7+i)
        edge(6,7+i)
    for j,(a,b) in enumerate(combinations(range(7,12),2)):
        if m>>j & 1:
            edge(a,b)
    return tuple(g)

ROOT = ((tuple(range(5)),6),) + tuple(
    (tuple(j for j in range(6) if j!=i),7+i) for i in range(5))

def append(g,t):
    n = len(g)
    return tuple(a | (((t>>i)&1)<<n) for i,a in enumerate(g)) + (t,)

def path8(g):
    full = (1<<len(g))-1
    def go(p,avail):
        if len(p)==8:
            return p
        a = g[p[-1]]
        choices = a & avail
        while choices:
            b = choices & -choices
            choices ^= b
            q = go(p+(b.bit_length()-1,),avail & ~a)
            if q is not None:
                return q
    for i in range(len(g)):
        p = go((i,),full ^ (1<<i))
        if p is not None:
            return p
    return None

@lru_cache(maxsize=6)
def cols(n):
    full = (1<<(1<<n))-1
    return full, tuple(
        full//((1<<(2*h))-1)*(((1<<h)-1)<<h)
        for h in (1<<i for i in range(n)))

@lru_cache(maxsize=24000)
def cube(n,ones,zeros):
    v,c = cols(n)
    for i in bits(ones):
        v &= c[i]
    for i in bits(zeros):
        v &= ~c[i]
    return v

@lru_cache(maxsize=6)
def subsets7(n):
    return [(v,sum(1<<i for i in v)) for v in combinations(range(n),7)]

def permitted(g):
    # Deleting the fresh vertex from P8 leaves one or two path components.
    n = len(g)
    bad = 0
    for vv,s in subsets7(n):
        deg = [(g[i]&s).bit_count() for i in vv]
        if max(deg)>2 or sum(deg) not in (10,12):
            continue
        left = s
        ends = []
        while left:
            front = left & -left
            comp = front
            while front:
                nb = 0
                for i in bits(front):
                    nb |= g[i]
                front = nb & s & ~comp
                comp |= front
            left ^= comp
            ep = tuple(i for i in bits(comp) if (g[i]&s).bit_count()<=1)
            if not ep or len(ends)==2:
                break
            ends.append(ep)
        else:
            for att in product(*ends):
                ones = sum(1<<i for i in att)
                bad |= cube(n,ones,s^ones)
    return cols(n)[0] ^ bad

def obligations(g,states):
    # Never identify states by robber type. Equal one-round demands suffice
    # only for this hitting formula; retain a legal labelled move for each.
    n=len(g)
    closed=tuple(a | 1<<i for i,a in enumerate(g))
    opts=[tuple(bits(a)) for a in closed]
    out={}
    for C,r in states:
        assert len(C)==5 and all(not (closed[c]>>r & 1) for c in C)
        for move in product(*(opts[c] for c in C)):
            seen=0
            d=0
            for v in move:
                seen |= closed[v]
                d |= 1<<v
            if not (closed[r] & ~seen):
                key=(r,d)
                if key not in out:
                    out[key]=(C,move)
    return out

def domains(g,states):
    legal=permitted(g)
    obs=obligations(g,states)
    ds={}
    for r,d in obs:
        assert not (d>>r & 1)
        ds[r,d]=legal & cube(len(g),1<<r,d)
    return obs,ds

def bestkey(ds):
    return min(ds,key=lambda k:(ds[k].bit_count(),k[0],tuple(bits(k[1]))))
'''
(work/"joint.py").write_text(source)
exec(source)

import json, time
start=time.monotonic()
rows={}
for mask in range(1024):
    g=seed(mask)
    if path8(g) is not None:
        continue
    obs,ds=domains(g,ROOT)
    key=bestkey(ds)
    rows[mask]=(len(ds),ds[key].bit_count(),key,list(bits(ds[key])))
    if mask==59:
        for mv in ((0,1,3,4,5),(0,8,1,4,5)):
            d=sum(1<<v for v in mv)
            direct=[t for t in range(4096) if t>>10&1 and not t&d
                    and path8(append(g,t)) is None]
            assert direct==list(bits(ds[10,d]))
            print("mask 59 calibration:",mv,direct)
(work/"roots.json").write_text(json.dumps(rows))
from collections import Counter
print("workspace:",work)
print("P8-free seeds:",len(rows),"minimum-domain histogram:",
      sorted(Counter(v[1] for v in rows.values()).items()))
live=[m for m,x in rows.items() if x[1]]
print("nonempty-domain examples (mask, demands, smallest size, types):",
      [(m,rows[m][0],rows[m][1],rows[m][3]) for m in live[:8]+live[-4:]])
print("seconds:",round(time.monotonic()-start,2))
```
