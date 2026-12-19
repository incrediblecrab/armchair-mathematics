```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

E = 255
pts = [1 << i for i in range(8)]
pairs = [pts[i] | pts[i+4] for i in range(4)]
A, B = pairs[0], pairs[2]
def sub(x,y): return not (x & ~y)
def label(x): return ''.join(str(i+1) for i in range(8) if x & pts[i])
lines = [p|q for p,q in combinations(pts,2)]
quads = {p|q for p,q in combinations(pairs,2)} - {A|B}
planes = sorted(quads | {p|q|r for p,q,r in combinations(pts,3)
                         if not any(sub(p|q|r,h) for h in quads)})
flats = [0]+pts+lines+planes+[E]
var = [s for s in lines+planes if s not in (A,B)]
bit = {s:1<<i for i,s in enumerate(var)}
ev = [s for s in var if s in lines or sub(A,s) or sub(B,s)]
el = sum(bit[s] for s in lines if s in bit)
def event(C,s):
    return sub(C,s) if s in planes else not any(sub(C|s,h) for h in planes)
ea,eb = [sum(bit[s] for s in ev if event(C,s)) for C in (A,B)]
def packs(ss,used=0,j=0):
    yield ()
    for i in range(j,len(ss)):
        s,d = ss[i]
        if not (d & used):
            for rest in packs(ss,used|d,i+1):
                yield (s,)+rest

rules = {(bit[l],bit[h]) for l in lines if l in bit for h in planes if sub(l,h)}
tests = []
for U,G in combinations(flats,2):
    if not sub(U,G): continue
    ss = [(s,s & ~U) for s in lines+planes if U!=s!=G and sub(U,s) and sub(s,G)]
    for S in packs(ss):
        k = len(S)
        if k < 2: continue
        i,j = [int(sub(C,G))+(k-1)*int(sub(C,U))-sum(sub(C,s) for s in S)
               for C in (A,B)]
        assert i in (0,1) and j in (0,1)
        if j==0: tests.append((U,G,S,i))
        if i==j==0:
            for s,t in combinations(S,2):
                if s in bit and t in bit:
                    rules.add((bit[s]|bit[t],bit.get(U,0)))
rules = sorted(rules)
@lru_cache(None)
def close(x):
    while True:
        old=x
        for req,out in rules:
            if x&req==req:
                if not out: return -1
                x |= out
        if x==old: return x
def skeletons(x=0,forbid=0,j=0):
    yield x
    for i in range(j,len(ev)):
        b=bit[ev[i]]
        if not x&b:
            z=close(x|b)
            if z>=0 and not z&forbid: yield from skeletons(z,forbid,i+1)
            forbid |= b

# A height-two residual line forces all its incident residual planes to
# height two, hence its residual delta is zero and P0 counts such lines.
# Scan the only negative strips up to exchanging the two marked lines.
hist,example,witness = Counter(),{},Counter()
evset=set(ev)
for x in skeletons():
    ma,mb,n = [(x & y).bit_count() for y in (ea,eb,el)]
    assert n==ma*mb
    for u in range(2,mb):
        assert ma<2
        lo={s:(2 if s==E or x & bit.get(s,0) else 0) for s in flats}
        hi={s:(2 if s==E or x & bit.get(s,0) else
               1 if s in evset else 2 if s in var else 0) for s in flats}
        # Only packings where the v coefficient cancels: a violation here
        # excludes every v, including the unbounded tail. Use optimistic
        # bounds on both endpoints and pessimistic lower bounds on demands.
        failures=[(U,G,S) for U,G,S,i in tests
                  if hi[G]+(len(S)-1)*hi[U]+i*u < sum(lo[s] for s in S)]
        idx=(ma,mb,u,bool(failures))
        hist[idx]+=1
        if failures:
            U,G,S=min(failures,key=lambda z:(len(z[2]),-z[0].bit_count()))
            witness[(label(U),label(G),len(S))]+=1
        else:
            example[idx]=([label(s) for s in lines if x&bit.get(s,0)],
                          [label(s) for s in planes if sub(B,s) and x&bit[s]])
print("negative strips up to swapping A,B; key=(mA,mB,u,excluded for all v)")
for k in sorted(hist): print(k,hist[k],example.get(k,''))
print("short packing witnesses grouped by (U,G,demand count):",sorted(witness.items()))
```
