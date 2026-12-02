```python
from itertools import product
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which

print("Presburger solvers:",
      {x: find_library(x) for x in ("isl", "z3")},
      {x: bool(find_spec(x)) for x in ("islpy", "z3")},
      {x: which(x) for x in ("isl", "z3", "cvc5")})

R = [(r, sum(r)) for r in product(range(4), repeat=4)
     if not ((r[1]+r[3]) % 4 or (r[2]+r[3]) % 2)]

def profiles(M):
    masks = {}
    for h in range(4):
        for small in product(range(4), repeat=3):
            main = M-sum(small)
            if main < 0:
                continue
            m = small[:h]+(main,)+small[h:]
            mask = 0
            for r, start in R:
                if all(i <= j for i,j in zip(r,m)):
                    blocks = sum((j-i)//4 for i,j in zip(r,m))
                    mask |= ((16**(blocks+1)-1)//15) << start
            masks[mask] = (h,small)
    kept = []
    for mask in sorted(masks, key=int.bit_count):
        if not any(mask & x == x for x in kept):
            kept.append(mask)
    return [(x,masks[x]) for x in kept]

def signature(mask,M):
    out = []
    for k in range(4):
        ts = [t for t in range(k,M+1,4) if (mask>>t)&1]
        if ts:
            assert len(ts) == (ts[-1]-ts[0])//4+1
            out.append((ts[0],M-ts[-1]))
        else:
            out.append(None)
    return tuple(out)

previous = {}
for M in range(5,81):
    p = [(signature(x,M),example) for x,example in profiles(M)]
    sig = frozenset(s for s,_ in p)
    if sig != previous.get(M%4):
        print("M =", M, "minimal tag profiles (first t, M - last t) by residue:",
              p if M >= 16 else len(p))
    previous[M%4] = sig
```

