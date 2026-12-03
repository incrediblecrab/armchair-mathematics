```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def mask(vs):
    return sum(1 << v for v in set(vs))

def graph(n, edges):
    A = [0]*n
    for v,w in edges:
        assert v != w
        A[v] |= 1<<w
        A[w] |= 1<<v
    return A

def near(A,x):
    z = x
    for v in bits(x):
        z |= A[v]
    return z

def cycles(A):
    def extend(p,used):
        if len(p)==6:
            if p[1]<p[-1] and A[p[-1]] & 1<<p[0]:
                yield p
            return
        cand = A[p[-1]] & ~used & ~((1<<(p[0]+1))-1)
        for u in p[(len(p)==5):-1]:
            cand &= ~A[u]
        for v in bits(cand):
            yield from extend(p+(v,), used | 1<<v)
    for v in range(len(A)):
        yield from extend((v,),1<<v)

C = list(combinations_with_replacement(range(6),3))
ci = {c:i for i,c in enumerate(C)}
M = [tuple({ci[tuple(sorted(d))] for d in product(*[
    [(v-1)%6,v,(v+1)%6] for v in c])}) for c in C]

def rim_game(A,p):
    full = (1<<len(A))-1
    S = [full & ~near(A,mask(p[v] for v in c)) for c in C]
    layers = []
    while True:
        layers.append(sum(x.bit_count() for x in S))
        if not all(S):
            return len(layers),layers
        R = [near(A,x) for x in S]
        N = []
        for x,moves in zip(S,M):
            for j in moves:
                x &= R[j]
                if not x:
                    break
            N.append(x)
        if N==S:
            return 0,layers
        S = N

# Test whether adding both true and false alternatives for every possible
# rim vertex makes evasion independent of the cops' choice of cycle.
T = bytes.fromhex("09 0a 0b 0d 11 12 13 14 15 24 25 26 28 2a 32")
missing = """
09:0a,0b,0d  0a:11,13,28,32  0b:11,28  0d:11,28
11:12,13,14  12:13,32  13:14  14:15,25,26,32
24:25,26  25:28  26:28  28:2a
"""
nonedges = set()
for part in missing.split():
    a, bs = part.split(":")
    nonedges.update((int(a,16), int(b,16)) for b in bs.split(","))
def adj(a,b):
    if b<6:
        return (a-b)%6 in (1,5)
    if a<6:
        return T[b-6] & (1<<a)
    return (T[a-6],T[b-6]) not in nonedges

base = graph(21,((a,b) for a,b in combinations(range(21),2) if adj(a,b)))
B = graph(84, ((a,b) for a,b in combinations(range(84),2)
                if (b-a in (1,3) if a//4==b//4 else base[a//4] & 1<<(b//4))))
# A hole of order six in this substitution uses six distinct bags:
# an induced C6 has no proper nonsingleton module and no bag contains one.
stat = Counter()
for p in cycles(base):
    if near(base,mask(p))==(1<<21)-1:
        stat[rim_game(B,tuple(4*v for v in p))[0]] += 1
print("C4 substitution: base dominating-cycle orbits under bag symmetries",
      "by worst capture turn (0=evasion):",sorted(stat.items()))
print("substitution dominating pair:",
      near(B,mask(4*(6+T.index(t)) for t in (0x0d,0x32)))==(1<<84)-1)

# In the disjoint-pair graph, delete the pair of row labels so the six
# row-leaf pairs form a dominating rim. All choices of three leaves are
# equivalent. Test the actual restricted game, not a type overapproximation.
for q in range(5,11):
    D = [p for p in combinations(range(q),2) if p!=(0,1)]
    A = graph(len(D), ((a,b) for a,b in combinations(range(len(D)),2)
                        if not set(D[a]).intersection(D[b])))
    p = tuple(D.index(v) for v in ((0,2),(1,3),(0,4),(1,2),(0,3),(1,4)))
    assert near(A,mask(p))==(1<<len(A))-1
    h,layers = rim_game(A,p)
    print("disjoint pairs except 01; q, n, rim worst capture turn, layers:",
          q,len(A),h,layers)
    if q<=7:
        holes = list(cycles(A))
        dom = [s for s in holes if near(A,mask(s))==(1<<len(A))-1]
        print("  total C6s, dominating, capture-turn histogram:",
              len(holes),len(dom),dict(Counter(rim_game(A,s)[0] for s in dom)))
```
