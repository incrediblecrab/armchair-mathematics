```python
from itertools import product, combinations_with_replacement
from collections import Counter

types = [(a,b,15-a-b,c,h) for a,b in product(range(1,8), repeat=2)
         if 1 <= 15-a-b <= 7 for c in range(2,7) for h in range(8)]
def local(t):
    a,b,d,c,h = t
    s = [set() for _ in range(8)]
    for x,y,z in product(range(a+1),range(b+1),range(d+1)):
        j = x+y+z
        v = (y+h*z)%8
        s[(x-y+c*z)%8].add(16*j+v)
    return [tuple(sorted(u)) for u in s]

profiles = [local(t) for t in types]
keep = sum(255 << (16*j) for j in range(73))
def add(B,U):
    A = 0
    for shift in U:
        A |= B << shift
    return (A | (A >> 8)) & keep

hist = {r:Counter() for r in (5,7,9)}
d0fails = {r:[] for r in hist}
for t,P in zip(types,profiles):
    masks = {r:0 for r in hist}
    for delta,U in enumerate(P):
        B = 1
        for n in range(1,10):
            B = add(B,U)
            if n in hist and (B >> (16*8*n)) & 1:
                masks[n] |= 1 << delta
    for r,m in masks.items():
        hist[r][m.bit_count()] += 1
        if not m&1:
            d0fails[r].append((t,m))
        if not m:
            print("ALL EIGHT INFEASIBLE",r,t)
print("homogeneous types:",len(types))
for r in hist:
    print("r",r,"feasible-delta-count histogram",sorted(hist[r].items()),
          "delta=0 failures",len(d0fails[r]),"examples",d0fails[r][:6])

def bits(U):
    return sum(1 << p for p in U)
raw = {bits(P[0]):t for t,P in zip(types,profiles)}
mins = []
for B in sorted(raw,key=int.bit_count):
    if not any(B & M == M for M in mins):
        mins.append(B)
print("delta=0 distinct profiles",len(raw),"inclusion-minimal",len(mins),
      "size histogram",sorted(Counter(m.bit_count() for m in mins).items()))

def reverse_for_target(U,J):
    return bits(16*(J-p//16)+(-p%16)%8 for p in U if p//16<=J)
Us = [P[0] for P in profiles]
orig = list(map(bits,Us))
rev = [reverse_for_target(U,16) for U in Us]
bad = [(i,j) for i,j in combinations_with_replacement(range(len(types)),2)
       if not(orig[i]&rev[j])]
print("unordered site pairs infeasible for length 16, delta=0, tag=0:",
      len(bad),"of",len(types)*(len(types)+1)//2)
print("bad pair examples",[(types[i],types[j]) for i,j in bad[:6]])
```
