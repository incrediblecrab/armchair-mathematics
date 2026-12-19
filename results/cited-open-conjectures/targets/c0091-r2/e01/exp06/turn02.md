```python
from functools import cache
from itertools import combinations, permutations
import numpy as np

def rgs(n, k, t=(), h=0):
    if len(t) == n:
        yield t
    else:
        for x in range(min(k, h+1)):
            yield from rgs(n, k, t+(x,), max(h, x+1))

def canon(t):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in t)

states = [s for s in rgs(8, 16) if all(s[i] != s[4+i] for i in range(4))]
idx = {s:i for i,s in enumerate(states)}
N = len(states)
swap = np.array([idx[canon(s[4:]+s[:4])] for s in states])

# For a canonical internal quartet A, map every packed exterior quartet to
# the state of (A, exterior). Reverse halves for the incoming interface.
lut = {a:np.full(65536, -1, dtype=np.int16) for a in rgs(4, 4)}
@cache
def fresh_names(h, r):
    if not r:
        return np.empty((1,0), dtype=np.int32)
    return np.array(list(permutations(range(h,16), r)), dtype=np.int32)

for i,s in enumerate(states):
    a = s[:4]
    h = max(a)+1
    names = fresh_names(h, max(s)+1-h)
    key = np.zeros(len(names), dtype=np.int32)
    for j,x in enumerate(s[4:]):
        key |= (x if x<h else names[:,x-h]) << (4*j)
    lut[a][key] = i

@cache
def renamer(a):
    order = list(dict.fromkeys(a))
    order += [x for x in range(16) if x not in order]
    p = np.array([order.index(x) for x in range(16)], dtype=np.int32)
    b = np.arange(256)
    return lut[canon(a)], p[b&15] | (p[b>>4]<<4)

def state_ids(a, ext):
    table,p = renamer(a)
    out = table[p[ext&255] | (p[(ext>>8)&255]<<8)]
    assert np.all(out >= 0)
    return out

edge = lambda a,b: tuple(sorted((a,b)))
P = ({edge(i,(i+1)%5) for i in range(5)}
     | {edge(5+i,5+(i+2)%5) for i in range(5)}
     | {(i,5+i) for i in range(5)})
V = tuple(i for i in range(10) if i not in (0,5))
H = {e for e in P if set(e)<=set(V)}
ports, start = (1,4,7,8), (2,3,6,9)
cuts = [a+b for a,b in combinations(sorted(H),2) if set(a).isdisjoint(b)]
def removed(q):
    return {edge(*q[:2]),edge(*q[2:])}

orders = [a+b for x,y in [((0,1),(2,3)),((2,3),(0,1))]
          for a in (x,x[::-1]) for b in (y,y[::-1])]
order_ids = [np.array([idx[canon(tuple(s[i] for i in o)+tuple(s[4+i] for i in o))]
                       for s in states]) for o in orders]

@cache
def interiors(n,k):
    return np.array(list(rgs(n,k)), dtype=np.int8)

@cache
def options(k,h,center,known,slots):
    # h colours used so far. A completed neighbourhood introduces at most
    # one new colour because it already has an internal neighbour.
    old, new = [], []
    if len(set(known)) == 2:
        assert len(slots) == 1
        old.extend(x << (4*slots[0]) for x in known)
    else:
        a = known[0]
        for x in range(min(k,h+1)):
            if x in (a,center):
                continue
            dest = new if x==h else old
            if len(slots)==1:
                dest.append(x << (4*slots[0]))
            else:
                i,j = (4*b for b in slots)
                dest.extend(((a<<i)|(x<<j), (x<<i)|(a<<j), (x<<i)|(x<<j)))
    return tuple(np.array(z,dtype=np.uint32) for z in (old,new))

def transfer(vertices, edges, left, right, k):
    pos = {v:i for i,v in enumerate(vertices)}
    nbr = [[] for _ in vertices]
    slots = [[] for _ in vertices]
    c = interiors(len(vertices),k)
    ok = np.ones(len(c),dtype=bool)
    for a,b in edges:
        i,j = pos[a],pos[b]
        nbr[i].append(j)
        nbr[j].append(i)
        ok &= c[:,i] != c[:,j]
    for j,v in enumerate(left):
        slots[pos[v]].append(j)
    for j,v in enumerate(right):
        slots[pos[v]].append(4+j)
    for ns,ss in zip(nbr,slots):
        assert len(ns)+len(ss)==3 and ns
        if not ss:
            a,b,d = (c[:,i] for i in ns)
            ok &= (a==b).astype(np.int8)+(a==d)+(b==d)==1
    groups = [(i,tuple(ns),tuple(ss)) for i,(ns,ss) in enumerate(zip(nbr,slots)) if ss]
    mat = np.zeros((N if left else 1,N if right else 1),dtype=bool)
    total = 0
    for row in c[ok].tolist():
        levels = {max(row)+1:np.zeros(1,dtype=np.uint32)}
        for i,ns,ss in groups:
            known = tuple(row[j] for j in ns)
            nxt = {}
            for h,partial in levels.items():
                for delta,vals in enumerate(options(k,h,row[i],known,ss)):
                    if len(vals):
                        arr = (partial[:,None] | vals).ravel()
                        nxt.setdefault(h+delta,[]).append(arr)
            levels = {h:(xs[0] if len(xs)==1 else np.concatenate(xs)) for h,xs in nxt.items()}
        for ext in levels.values():
            total += len(ext)
            l = swap[state_ids(tuple(row[pos[v]] for v in left),ext)] if left else 0
            r = state_ids(tuple(row[pos[v]] for v in right),ext>>16) if right else 0
            mat[l,r] = True
    return mat,total

for k in (4,16):
    S,ns = transfer(tuple(range(10)), P-removed(start), (), start, k)
    F,nf = transfer(V, H, ports, (), k)
    S,F = S[0],F[:,0]
    print("palette",k,"cap partitions",ns,nf,"cap states",S.sum(),F.sum(),
          "intersection",(S&F).sum(),flush=True)
    good = np.ones(int(F.sum()), dtype=bool)
    min_degree, zero_cases = N,0
    transitions, partitions = [],[]
    for q in cuts:
        m,count = transfer(V,H-removed(q),ports,q,k)
        transitions.append(int(m.sum()))
        partitions.append(count)
        rows = m[F]
        for p in order_ids:
            deg = rows[:,F[p]].sum(axis=1)
            min_degree = min(min_degree,int(deg.min()))
            good &= deg>0
            zero_cases += int((deg==0).sum())
    print("palette",k,"local partition range",(min(partitions),max(partitions)),
          "transition range",(min(transitions),max(transitions)),
          "letters",len(cuts)*len(order_ids),"cap-state/letter checks",len(good)*len(cuts)*len(order_ids),
          "zero-successor checks",zero_cases,"min successors in final-cap set",min_degree,
          "backward core first iteration",int(good.sum()),flush=True)
```
