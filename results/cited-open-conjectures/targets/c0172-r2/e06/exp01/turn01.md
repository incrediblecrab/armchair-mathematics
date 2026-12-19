```python
from itertools import product
from collections import Counter
import shutil

words = list(product(range(4), repeat=5))
def proper3(w):
    return len(set(w)) == 3 and all(w[i] != w[i-1] for i in range(5))
def canon(w):
    d = {}
    return tuple(d.setdefault(c, len(d)) for c in w)
def sat(m):
    return 15 if m.bit_count() >= 3 else m
def mask(colors):
    m = 0
    for c in colors:
        m |= 1 << c
    return m

# Exact cap signatures, with the hub retired and ring vertices still live.
caps = [set() for _ in range(32)]
for a in words:
    for h in range(4):
        R = sum(1 << i for i in range(5) if len({h,a[i],a[(i+1)%5]}) == 3)
        bare = [sat(mask((h,a[i-1],a[(i+1)%5]))) for i in range(5)]
        M = R
        while True:
            if M or len(set(a)) >= 3:
                caps[M].add((a,tuple(15 if M & ((1<<i)|(1<<((i-1)%5))) else bare[i]
                                      for i in range(5))))
            if not M:
                break
            M = (M-1) & R
print("cap signature size histogram:", sorted(Counter(map(len,caps)).items()))
print("cap finished signature range:", min(sum(s==(15,)*5 for a,s in C) for C in caps),
      max(sum(s==(15,)*5 for a,s in C) for C in caps))

# Test a common lower bound of those full sets: every proper 3-colored ring,
# with masks at least those supplied by a bare hub of the unused color.
A = [a for a in words if proper3(a)]
B = sorted(set(map(canon,A)))
def hubm(a):
    h = next(x for x in range(4) if x not in a)
    return tuple(sat(mask((a[i-1],a[(i+1)%5],h))) for i in range(5))
for a in A:
    q = hubm(a)
    for C in caps:
        assert any(w == a and all(x & y == y for x,y in zip(s,q)) for w,s in C)
print("common lower-bound ring patterns:", len(A), "labeled;", len(B), "color orbits")

def faces(k):
    s, f = 0, []
    for i,n in enumerate(k):
        for j in range(n):
            f.append((i,5+(s+j)%5,5+(s+j+1)%5))
        s += n
        f.append((i,(i+1)%5,5+s%5))
    return f
shapes = [k for k in product(range(5), repeat=5)
          if sum(k)==5 and k==min(k[i:]+k[:i] for i in range(5))]
ALL = (1<<1024)-1
marked = [sum(1<<m for m in range(1024) if (m>>j)&1) for j in range(10)]
closed = finish = both = 0
bad = []
for k in shapes:
    f = faces(k)
    inc = [[j for j,t in enumerate(f) if i in t] for i in range(10)]
    nbr = [set(v for j in js for v in f[j])-{i} for i,js in enumerate(inc)]
    touch = []
    for js in inc:
        t = 0
        for j in js:
            t |= marked[j]
        touch.append(t)
    reproduce, accept = ALL, 0
    for b in B:
        out, q = 0, hubm(b)
        for a in A:
            w = a+b
            ok = ALL
            for j,(u,v,x) in enumerate(f):
                if len({w[u],w[v],w[x]}) != 3:
                    ok &= ~marked[j]
            past = hubm(a)
            for i in range(5):
                seen = past[i] | mask(w[v] for v in nbr[i])
                if seen.bit_count() < 3:
                    ok &= touch[i]
            ext = end = ok
            for i in range(5):
                seen = sat(mask(w[v] for v in nbr[5+i]))
                if seen & q[i] != q[i]:
                    ext &= touch[5+i]
                if seen != 15:
                    end &= touch[5+i]
            out |= ext
            accept |= end
        reproduce &= out
    closed += reproduce.bit_count()
    finish += accept.bit_count()
    both += (reproduce & accept).bit_count()
    if reproduce != ALL or accept != ALL:
        bad.append((''.join(map(str,k)),1024-reproduce.bit_count(),1024-accept.bit_count()))
print("shape-mark letters:",len(shapes)*1024,"reproduce:",closed,
      "finish using these output patterns:",finish,"both:",both)
print("strong-test misses (shape, reproduction, finishing):",bad)
print("available compiler:",shutil.which("c++") or shutil.which("g++"))
```
