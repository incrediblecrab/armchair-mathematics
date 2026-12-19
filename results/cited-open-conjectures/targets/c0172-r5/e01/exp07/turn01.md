```python
from itertools import product
from functools import lru_cache
from collections import deque, Counter

# Open disk: poles A,B and successive separators S,T. A guarded path
# has both guards adjacent to every path vertex. A mark in a triangular
# face adds one new vertex adjacent precisely to its three corners.
# V: path S--T, guards A,B. H: path A--z--B, guards S,T.
# A digit gives the subset of guards whose face is marked at that edge.
C = range(4)
bit = [1 << x for x in C]
sat = [15 if x.bit_count() >= 3 else x for x in range(16)]
def join(x,y): return sat[x | y]

@lru_cache(None)
def unit(g,h,x,y,m):
    if (m & 1 and len({g,x,y}) < 3) or (m & 2 and len({h,x,y}) < 3):
        return ()
    out = set()
    for u in (bit if m & 1 else [0]):
        for v in (bit if m & 2 else [0]):
            out.add(tuple(sat[k] for k in (
                bit[x]|bit[y]|u, bit[x]|bit[y]|v,
                bit[g]|bit[h]|bit[y]|u|v, bit[g]|bit[h]|bit[x]|u|v)))
    return tuple(out)

def maximal(rows):
    # For identical boundary colors, larger seen masks dominate.
    keep = []
    for row in sorted(set(rows), key=lambda q:-sum(x.bit_count() for x in q)):
        if not any(all((x|y)==y for x,y in zip(row,old)) for old in keep):
            keep.append(row)
    return tuple(sorted(keep))

alphabet = [("V",m) for m in C] + [("H",m,n) for m,n in product(C,repeat=2)]
def local(tile,b,s,t):
    if tile[0]=="V":
        return maximal(unit(0,b,s,t,tile[1]))
    rows = set()
    for z in C:
        for i,j,a,k in unit(s,t,0,z,tile[1]):
            for I,J,K,B in unit(s,t,z,b,tile[2]):
                if join(k,K)==15:
                    rows.add((a,B,join(i,I),join(j,J)))
    return maximal(rows)

table = {(q,b,s):tuple((t,a,d,l,r) for t in C for a,d,l,r in local(q,b,s,t))
         for q,b,s in product(alphabet,(0,1),C)}
for q in [('V',3),('H',3,3)]:
    print("unequal poles, terminal color pairs",q,
          sorted({(s,t) for s in C for t,*_ in table[q,1,s]}))

initial = tuple((s,0,0,0) for s in C)
@lru_cache(None)
def step(st,q,b):
    rows = [set() for _ in C]
    for s,A,B,L in st:
        for t,a,d,l,r in table[q,b,s]:
            if join(L,l)==15:
                rows[t].add((join(A,a),join(B,d),r))
    return tuple((t,*row) for t in C for row in maximal(rows[t]))

def counts(pair,degA=3,degB=3):
    return tuple(sum(r==15 and a.bit_count()>=degA and b.bit_count()>=degB
                     for _,a,b,r in st) for st in pair)

def search():
    start = (initial,initial)
    seen, todo = {}, deque()
    for q in alphabet:
        pair = tuple(step(start[b],q,b) for b in (0,1))
        # Only a one-tile V can have a pole of degree two.
        d = (2+bool(q[1]&1),2+bool(q[1]&2)) if q[0]=='V' else (3,3)
        if not any(counts(pair,*d)):
            return print("REJECT singleton",q,d,counts(pair,*d))
        if pair not in seen:
            seen[pair]=(q,)
            todo.append(pair)
    transitions=0
    by_orbit=Counter()
    while todo:
        pair=todo.popleft()
        for q in alphabet:
            nxt=tuple(step(pair[b],q,b) for b in (0,1))
            transitions+=1
            acc=counts(nxt)
            by_orbit[tuple(bool(x) for x in acc)]+=1
            if not any(acc):
                return print("REJECT",seen[pair]+(q,), "final maximal accepting states",acc)
            if nxt not in seen:
                seen[nxt]=seen[pair]+(q,)
                todo.append(nxt)
    print("EXHAUSTED arbitrary nonempty words; alphabet",len(alphabet),
          "reachable macrostate pairs",len(seen),"noninitial transitions",transitions,
          "depth histogram",sorted(Counter(map(len,seen.values())).items()),
          "acceptance orbit histogram",sorted(by_orbit.items()))
search()
```
