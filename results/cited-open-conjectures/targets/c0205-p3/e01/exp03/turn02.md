```python
from itertools import combinations
from collections import Counter
import random, time

V = range(11)
H, ALL = 7, (1 << 11) - 1
E = [(x, y) for x in V for y in V if x != y and (x >= 3 or y >= 3)]
ei = {e:i for i,e in enumerate(E)}
M = (1 << len(E)) - 1
row = [sum(1 << i for i,(x,y) in enumerate(E) if x == v) for v in V]
col = [sum(1 << i for i,(x,y) in enumerate(E) if y == v) for v in V]
def bits(a):
    while a:
        t = a & -a
        yield t.bit_length()-1
        a ^= t

# Each surviving directed cut has a two-vertex separator S and no
# protected hub arc from A to B. An arc is critical iff it is alone
# on at least one such cut. Track all cut sizes in parallel.
cuts = []
for i,j in combinations(V, 2):
    s = (1 << i) | (1 << j)
    rem = ALL ^ s
    a = (rem-1) & rem
    while a:
        b = rem ^ a
        if not (a & H and b & H):
            cuts.append((a,s,b))
        a = (a-1) & rem
nbytes = (len(cuts)+7)//8
cb = [bytearray(nbytes) for _ in E]
pb = [bytearray(nbytes) for _ in range(5)]
for j,(a,s,b) in enumerate(cuts):
    z,t = j//8, 1 << (j%8)
    for x in bits(a):
        for y in bits(b):
            cb[ei[x,y]][z] |= t
    for p in bits(a.bit_count()*b.bit_count()):
        pb[p][z] |= t
C = [int.from_bytes(v, 'little') for v in cb]
P0 = tuple(int.from_bytes(v, 'little') for v in pb)
def update(p, mask, add):
    q = []
    carry = mask
    for value in p:
        q.append(value ^ carry)
        carry &= value if add else ~value
    assert not carry
    return tuple(q)
def single(p):
    return p[0] & ~(p[1] | p[2] | p[3] | p[4])
def score(g):
    return sum((g & row[v]).bit_count() == (g & col[v]).bit_count() == 3
               for v in range(3,11))
def finish(g,p,order):
    crit = single(p)
    for i in order:
        if not (crit & C[i]):
            p = update(p, C[i], False)
            crit = single(p)
            g ^= 1 << i
    return g,p
def from_rows(out):
    g = sum(1 << i for i,(x,y) in enumerate(E) if out[x] & (1 << y))
    p = P0
    for i in bits(M ^ g):
        p = update(p, C[i], False)
    return g,p
def rows(g):
    return [sum(1 << y for y in V if y != x and
                ((x < 3 and y < 3) or g & (1 << ei[x,y])))
            for x in V]
def show(g,p):
    print("best outgoing masks incl clique",rows(g),
          "private (in,out)",[((g&col[v]).bit_count(),(g&row[v]).bit_count())
                              for v in range(3,11)], flush=True)
    for i in bits(g):
        assert C[i] & single(p)
    assert (p[0]|p[1]|p[2]|p[3]|p[4]).bit_count() == len(cuts)

rng = random.Random(261014979)
initial = from_rows([14,261,1067,704,168,1554,769,276,1120,448,208])
best = score(initial[0])
elite = {best:[initial]}
hist = Counter()
allbest = initial
start = time.monotonic()
print("nontrivial protected-clique cut constraints",len(cuts),flush=True)
for it in range(1,180001):
    if time.monotonic()-start > 220:
        break
    if it % 50 == 0:
        order = list(range(len(E)))
        rng.shuffle(order)
        g,p = finish(M,P0,order)
    else:
        levels = sorted(kk for kk in elite if elite[kk] and kk <= best+3)
        level = levels[0] if rng.random()<0.67 else rng.choice(levels)
        g,p = rng.choice(elite[level])
        old = g
        missing = list(bits(M ^ g))
        if rng.random() < 0.50:
            extra = rng.sample(missing, rng.choice((1,2,3,4,6,9,15,23)))
        else:
            joint = [v for v in range(3,11) if
                     (g&row[v]).bit_count() == (g&col[v]).bit_count() == 3]
            v = rng.choice(joint)
            protect = rng.choice((row[v], col[v]))
            incident = list(bits(protect & ~g))
            extra = rng.sample(incident,min(len(incident),rng.randint(1,4)))
            extra += rng.sample(missing,rng.choice((0,2,4,7,12)))
            extra = list(dict.fromkeys(extra))
        for i in extra:
            g |= 1 << i
            p = update(p,C[i],True)
        order = list(bits(old))
        rng.shuffle(order)
        # Often scan old arcs first so a new arc can replace one or more
        # of them. Sometimes defer those protecting a joint vertex.
        if rng.randrange(3) == 0:
            v = rng.choice(range(3,11))
            protect = rng.choice((row[v],col[v]))
            order.sort(key=lambda i: bool(protect & (1<<i)))
        if rng.randrange(5):
            rng.shuffle(extra)
            order.extend(extra)
        else:
            order.extend(extra)
            rng.shuffle(order)
        g,p = finish(g,p,order)
    b = score(g)
    hist[b] += 1
    if b < best:
        best,allbest = b,(g,p)
        print("record",b,"at",it,flush=True)
        show(g,p)
    if b == 0:
        break
    if b <= best+3:
        pool = elite.setdefault(b,[])
        if all(g != t[0] for t in pool):
            if len(pool)<48:
                pool.append((g,p))
            else:
                pool[rng.randrange(len(pool))] = (g,p)
g,p = allbest
print("finished",sum(hist.values()),"hist",sorted(hist.items()),"best",best)
show(g,p)
print("canonical order: lexicographic absent nonhub arcs, then lexicographic retained nonhub arcs")
print("retained arc : separator",[(E[i],tuple(bits(cuts[next(bits(C[i]&single(p)))][1])))
                                  for i in bits(g)])
```
