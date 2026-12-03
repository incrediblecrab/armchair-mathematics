```python
import itertools, json, shutil, tempfile, time
from pathlib import Path
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="sivaraman14-", dir="."))
print("work:", work, "compiler:", shutil.which("g++") or shutil.which("clang++"),
      "geng:", shutil.which("geng") or shutil.which("nauty-geng"), flush=True)

lib = r'''
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def has_p6(g):
    def extend(v, allowed, length):
        choices = allowed & g[v]
        if length == 5:
            return bool(choices)
        later = allowed & ~g[v]
        return any(extend(w, later, length+1) for w in bits(choices))
    full = (1 << len(g))-1
    return any(extend(v, full ^ (1 << v), 1) for v in range(len(g)))

def components(g):
    left = (1 << len(g))-1
    while left:
        todo = left & -left
        comp = 0
        while todo:
            b = todo & -todo
            comp |= b
            todo = (todo ^ b) | (g[b.bit_length()-1] & ~comp)
        yield comp
        left &= ~comp

def one_cop(g, comp):
    while comp & (comp-1):
        for i in bits(comp):
            a = (g[i] | 1 << i) & comp
            if any(not (a & ~(g[j] | 1 << j)) for j in bits(g[i] & comp)):
                comp ^= 1 << i
                break
        else:
            return False
    return True

def canon(g):
    def rec(p):
        while True:
            new = []
            for s in p:
                groups = {}
                for i in bits(s):
                    key = tuple((g[i] & t).bit_count() for t in p)
                    groups[key] = groups.get(key, 0) | 1 << i
                new.extend(groups[k] for k in sorted(groups))
            if len(new) == len(p):
                break
            p = new
        if len(p) == len(g):
            order = [t.bit_length()-1 for t in p]
            val = 0
            for j, v in enumerate(order):
                for w in order[:j]:
                    val = 2*val + ((g[v] >> w) & 1)
            return val
        _, h = min((s.bit_count(), j) for j,s in enumerate(p) if s & (s-1))
        s = p[h]
        previous, keys = [], []
        for i in bits(s):
            if any(not ((g[i] ^ g[j]) & ~((1 << i) | (1 << j))) for j in previous):
                continue
            previous.append(i)
            b = 1 << i
            keys.append(rec(p[:h] + [b, s ^ b] + p[h+1:]))
        return min(keys)
    return rec([(1 << len(g))-1])
'''
(work/"small.py").write_text(lib)
exec(lib)

atlas = nx.graph_atlas_g()
parents = [tuple(sum(1 << j for j in G[i]) for i in range(7))
           for G in atlas if len(G) == 7]
assert len(parents) == 1044 and len({canon(g) for g in parents}) == 1044
parents = [g for g in parents if not has_p6(g)]

def save(n, graphs):
    hard = [g for g in graphs if any(not one_cop(g,c) for c in components(g))]
    disconnected = sum(len(list(components(g))) > 1 for g in hard)
    (work/f"F{n}.json").write_text(json.dumps(hard, separators=(",",":")))
    print(f"|F|={n} d={13-n} all_P6_free={len(graphs)}"
          f" hard={len(hard)} connected_hard={len(hard)-disconnected}"
          f" disconnected_hard={disconnected}", flush=True)

save(7, parents)
start = time.monotonic()
for n in (8,9,10):
    d = 13-n
    children = {}
    for g in parents:
        deg = [a.bit_count() for a in g]
        if max(deg) > d:
            continue
        eligible = sum(1 << i for i,e in enumerate(deg) if e < d)
        m = eligible
        while True:
            k = m.bit_count()
            # Every graph can be built by adding one of its minimum-degree vertices last.
            if k <= d and all(e + ((m >> i) & 1) >= k for i,e in enumerate(deg)):
                h = tuple(a | (((m >> i) & 1) << (n-1)) for i,a in enumerate(g)) + (m,)
                if not has_p6(h):
                    children.setdefault(canon(h), h)
            if not m:
                break
            m = (m-1) & eligible
    parents = list(children.values())
    save(n, parents)
print("seed enumeration complete; seconds:", round(time.monotonic()-start,2))
```
