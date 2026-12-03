```python
from math import comb
from functools import lru_cache
from collections import Counter

def ci(*degrees):
    h = [1]
    for d in degrees:
        p = [0] * (len(h) + d - 1)
        for i, v in enumerate(h):
            for j in range(d):
                p[i+j] += v
        h = p
    return tuple(h)

HA, HB, HC, HD = ci(3,3,3,3), ci(3,3,3), ci(2,3,3,3), ci(2,3,3)

@lru_cache(None)
def mac(n, i):
    v = 0
    for j in range(i, 0, -1):
        if not n:
            break
        k = j
        while comb(k+1, j) <= n:
            k += 1
        n -= comb(k, j)
        v += comb(k+1, j+1)
    return v

def growth(h):
    if not any(h):
        return True
    if h[0] != 1:
        return False
    return all(h[i+1] <= mac(h[i], i) - int(i >= 2 and h[i] > 0)
               for i in range(1, len(h)-1))

@lru_cache(None)
def fits(h, H):
    if len(h) != len(H) or any(v < 0 or v > u for v,u in zip(h,H)):
        return False
    linked = tuple(u-v for u,v in zip(H,reversed(h)))
    return growth(h) and growth(linked)

def generate(H, prefix, length=None):
    if length is not None and (sum(prefix) > length or
                                sum(prefix) + sum(H[len(prefix):]) < length):
        return
    if len(prefix) == len(H):
        if fits(prefix,H):
            yield prefix
        return
    i = len(prefix)-1
    cap = H[i+1]
    if i >= 1:
        cap = min(cap, mac(prefix[i],i) - int(i >= 2 and prefix[i] > 0))
    for x in range(cap+1):
        yield from generate(H,prefix+(x,),length)

def at(h,i):
    return h[i] if 0 <= i < len(h) else 0

def fits_padded(h,H):
    return not any(h[len(H):]) and fits(tuple(at(h,i) for i in range(len(H))),H)

As = [a for a in generate(HA,(1,4,10),35)
      if sum(a[:5]) <= 30 and sum(a[6:]) <= 1 and a[4] >= 5 and a[3] <= 10]
Bs = list(generate(HB,(1,3,6)))
Ds = list(generate(HB,(1,3)))
records = []
for a in As:
    for b in Bs:
        c = tuple(a[i+1]-at(b,i+1) for i in range(len(HC)))
        if not fits(c,HC) or any(at(c,i)>a[i] for i in range(len(c))):
            continue
        # D=C/ell C is a quotient of B; F=C/(0:ell) is a quotient of C.
        # c_i = d_i + f_{i-1}. If Q mod ell is nonzero, D also fits HD.
        witnesses = []
        for d in Ds:
            if any(x>y for x,y in zip(d,b)):
                continue
            f = tuple(at(c,i+1)-at(d,i+1) for i in range(len(HC)))
            if fits(f,HC) and all(x<=y for x,y in zip(f,c)):
                witnesses.append((d,f,fits_padded(d,HD)))
        records.append((a,b,c,witnesses))

print("CI vectors A,B,C,D(nonzero plane quadric):", HA,HB,HC,HD)
print("A profiles before splitting:",len(As), "B profiles:",len(Bs))
print("A,B,C profiles before compatibility:",len(records))
print("after B -> C/ell C:",sum(bool(w) for a,b,c,w in records))
print("with Q mod ell nonzero:",sum(any(t[2] for t in w) for a,b,c,w in records))
print("compatible profiles by (length B,length C):",
      sorted(Counter((sum(b),sum(c)) for a,b,c,w in records if w).items()))
live = [r for r in records if r[3]]
for a,b,c,w in live[:80]:
    wq = [t for t in w if t[2]]
    print("A",a,"B",b,"C",c,"#D",len(w),"#D with plane quadric",len(wq),
          "sample D", (wq or w)[0][0])
```
