```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="rankgate_", dir="."))
source = r'''
from collections import Counter
import numpy as np

M = 2046
order = (2, 3, 1, 4, 0, 5)
def low(k):
    return (1 << k) - 1
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b
def pack(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

K = np.arange(11, dtype=np.int8)
prefix = np.array([[(w & low(k)).bit_count() for k in range(11)]
                   for w in range(1024)], dtype=np.int8)
D = np.zeros((1024, 1024), dtype=np.int8)
for k in range(1, 11):
    col = prefix[:, k]
    np.maximum(D, col[:, None] + col - k, out=D)

types = [(u,w,c) for u in range(3) for w in range(1024) for c in range(3)
         if D[w,w] >= max(2*u, 2*c + 2*w.bit_count() - 10)]
index = {v:j for j,v in enumerate(types)}
N = len(types)
U,W,C = np.array(types, dtype=np.int16).T
wc = prefix[W,10]
ranks = 2-U+wc+C
wt = np.array([(1,2,1)[u]*(1,2,1)[c] for u,w,c in types], dtype=int)
weights = tuple(map(int,wt))
layers = [pack(wt==t) for t in (1,2,4)]
ALL = low(N)
def weight(S):
    return sum(t*(S & s).bit_count() for t,s in zip((1,2,4),layers))

bad = []
for j,(u,w,c) in enumerate(types):
    row = D[w,W] < np.maximum(u+U, c+C+w.bit_count()+wc-10)
    assert not row[j]
    bad.append(pack(row))
assert N == 2990 and weight(ALL) == 4944

def typeof(x):
    return (2-(x&3).bit_count(), (x>>2)&1023, (x>>12).bit_count())
def gate(i,r):
    a = 2+2*i
    t = min(a,r,max(2+i,r-5+i)-1)
    if t<0 or r-t>14-a:
        return None
    return low(t) | (low(r-t)<<a)
def outside(x,i):
    a = 2+2*i
    k = (x & low(a)).bit_count()
    return k<2+i or x.bit_count()-k>5-i

# Test the gate claim on the actual cube, independently of the type graph.
actual_products = []
for i in range(6):
    actual_products.append(sum(not outside(x,i) for x in range(1<<14)))
    for r in range(2,13):
        g = gate(i,r)
        outsiders = [x for x in range(1<<14) if x.bit_count()==r and outside(x,i)]
        assert bool(outsiders) == (g is not None)
        if outsiders:
            assert g in outsiders
            gp = [(g&low(k)).bit_count() for k in range(15)]
            assert all(all((x&low(k)).bit_count()<=gp[k] for k in range(15))
                       for x in outsiders)
assert max(actual_products)==M

outs, gates, escaped = {}, {}, {}
for i in range(6):
    k = 2-U+prefix[W,2*i]
    o = (k < 2+i) | (ranks-k > 5-i)
    for r in range(2,13):
        outs[i,r] = pack(o & (ranks==r))
        g = gate(i,r)
        j = index.get(typeof(g)) if g is not None else None
        gates[i,r] = j
        if j is not None:
            assert (outs[i,r]>>j)&1
            escaped[j] = sum(1<<h for h in range(6) if outside(g,h))
        else:
            assert not outs[i,r]

def children(S,E):
    i = next(i for i in order if not ((E>>i)&1))
    for r in range(2,13):
        j = gates[i,r]
        if j is not None and (S>>j)&1:
            yield (i,r), S & ~bad[j], E | escaped[j]
        S &= ~outs[i,r]
    # The unbranched case is contained in product i.
    assert weight(S)<=actual_products[i]

def frontier():
    stats = Counter()
    leaves = []
    def visit(S,E,path):
        stats["nodes"] += 1
        if weight(S)<=M:
            stats["raw_bound"] += 1
        elif E==63:
            leaves.append((path,S))
        else:
            stats["split_nodes"] += 1
            for key,child,e in children(S,E):
                visit(child,e,path+(key,))
    visit(ALL,0,())
    return leaves,stats
'''
(work / "rg14.py").write_text(source)
import sys
sys.path.insert(0,str(work.resolve()))
import rg14 as g
leaves, stats = g.frontier()
print("REPLAY_MODULE",work/"rg14.py")
print("types, total weight, product sizes:",g.N,g.weight(g.ALL),g.actual_products)
print("self-feasible gate ranks:",[[r for r in range(2,13) if g.gates[i,r] is not None]
                                  for i in range(6)])
print("branch counts before conflict covers:",dict(stats))
print("unresolved leaves, distinct neighborhoods:",len(leaves),len({S for _,S in leaves}))
from collections import Counter
print("unresolved by first gate:",sorted(Counter(p[0] for p,S in leaves).items()))
print("raw bound histogram (bins of 100):",sorted(Counter(g.weight(S)//100 for p,S in leaves).items()))
print("largest five:",sorted(((g.weight(S),p) for p,S in leaves),reverse=True)[:5])
```
