```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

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
n = 6+len(T)
V = range(n)
full = (1<<n)-1

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def bm(vs):
    return sum(1<<v for v in vs)

def adj(a,b):
    if b<6:
        return (a-b)%6 in (1,5)
    if a<6:
        return T[b-6] & (1<<a)
    return (T[a-6],T[b-6]) not in nonedges

A = [0]*n
for a,b in combinations(V,2):
    if adj(a,b):
        A[a] |= 1<<b
        A[b] |= 1<<a
assert sum(x.bit_count() for x in A) == 246
N = [x | 1<<v for v,x in enumerate(A)]
def near(x):
    out = 0
    for v in bits(x):
        out |= N[v]
    return out
def lab(v):
    return f"r{v}" if v<6 else f"x{T[v-6]:02x}"

# Enumerate induced cycles as cyclic orders, without rotation or reversal.
cycles = []
def extend(path,used):
    v = path[-1]
    if len(path)==6:
        if path[1] < v and A[v] & (1<<path[0]):
            cycles.append(path)
        return
    candidates = A[v] & ~used & ~((1<<(path[0]+1))-1)
    for u in path[(len(path)==5):-1]:
        candidates &= ~A[u]
    for w in bits(candidates):
        extend(path+(w,),used | 1<<w)
for v in V:
    extend((v,),1<<v)
domcycles = [p for p in cycles if near(bm(p))==full]
assert len(cycles) == len({bm(p) for p in cycles})
print("induced C6s",len(cycles),"dominating",len(domcycles))

C = list(combinations_with_replacement(range(6),3))
ci = {c:i for i,c in enumerate(C)}
M = [tuple({ci[tuple(sorted(d))] for d in product(*[
    [(v-1)%6,v,(v+1)%6] for v in c])}) for c in C]

def classify(p):
    S = [full & ~near(bm({p[v] for v in c})) for c in C]
    h = 1
    while all(S):
        R = [near(x) for x in S]
        Nxt = []
        for x,moves in zip(S,M):
            for j in moves:
                x &= R[j]
                if not x:
                    break
            Nxt.append(x)
        if Nxt==S:
            return 0,None
        S = Nxt
        h += 1
    return h,tuple(p[v] for v in C[S.index(0)])

counts = Counter()
examples = {}
for p in domcycles:
    h,c = classify(p)
    counts[h] += 1
    examples.setdefault(h,(tuple(map(lab,p)), tuple(map(lab,c)) if c else None))
print("dominating cycles by optimal worst capture turn (0 = rim evasion):",
      sorted(counts.items()))
for h in sorted(examples):
    print(h,examples[h])
print("designated cycle:",classify(tuple(range(6))))
print("four consecutive rim vertices dominate:", near(bm(range(4)))==full)
print("unrestricted dominating pair private check:",
      [list(map(lab,bits(full & ~N[6+T.index(t)]))) for t in (0x0d,0x32)],
      "common undominated:",
      list(bits(full & ~(N[6+T.index(0x0d)]|N[6+T.index(0x32)]))))
```
