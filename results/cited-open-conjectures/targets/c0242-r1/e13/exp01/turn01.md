```python
from math import comb
from itertools import product
from sympy import primerange, isprime
import numpy as np

def mask(indices):
    return sum(1 << int(i) for i in indices)

def positions(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def spaced(n):
    constraints = []
    for h, p in ((8, 1033), (2, 4133)):
        assert isprime(p) and n - 3 <= h*p <= n
        good = [w for w in range(1 << (h+1))
                if sum((-1)**j * comb(h,j) * ((w >> j) & 1)
                       for j in range(h+1)) % p == 0]
        print(n, "order", h*p, "allowed masks", good)
        for s in range(n-h*p+1):
            idx = [s+j*p for j in range(h+1)]
            constraints.append((mask(idx), [mask(idx[j] for j in positions(w)) for w in good]))
    K, words = 1, [0]  # F(0)=0; no restriction on the other endpoint
    for A, choices in constraints:
        words = [x | y for x in words for y in choices if not ((x ^ y) & K & A)]
        K |= A
    return K, words

def columns(n, p):
    m = n-3
    a, r = divmod(m, p)
    assert r+3 < p and a < p
    c = [1]
    for j in range(1,r+1):
        c.append((-c[-1]*(r-j+1)*pow(j,-1,p)) % p)
    dw = {}
    for h in range(a+1):
        factor = (-1)**h * comb(a,h)
        for t in range(r+4):
            dw[h*p+t] = tuple(factor*c[t-s] % p if 0 <= t-s <= r else 0
                              for s in range(4))
    return dw

def subset_vectors(cols, p):
    a = np.empty((1 << len(cols),4), np.int64)
    a[0] = 0
    for i, v in enumerate(cols):
        t = 1 << i
        np.add(a[:t], v, out=a[t:2*t])
        a[t:2*t] %= p
    return a

def decode(i, idx):
    return mask(idx[j] for j in positions(int(i)))

def joined(n, p, K, parents, special):
    d = columns(n,p)
    new = sorted(k for k in d if not (K >> k) & 1)
    K2 = K | mask(new)
    sk, words = special
    projection = sk & K2
    allowed = {w & projection for w in words}
    split = len(new)//2
    L, R = new[:split], new[split:]
    assert max(len(L),len(R)) <= 21, (n,p,len(new))
    powers = np.array([1,p,p*p,p**3], dtype=np.int64)
    left_keys = subset_vectors([d[k] for k in L],p) @ powers
    sort = np.argsort(left_keys)
    keys = left_keys[sort]
    del left_keys
    right = subset_vectors([d[k] for k in R],p)
    used = [k for k in d if (K >> k) & 1]
    C = np.array([d[k] for k in used],dtype=np.int64).reshape(-1,4)
    byteidx = np.array([k//8 for k in used],dtype=np.intp)
    bitidx = np.array([k%8 for k in used],dtype=np.uint8)
    width = (n+8)//8
    out = []
    before = 0
    batch = min(256,max(1,32768//len(right)))
    for start in range(0,len(parents),batch):
        pp = parents[start:start+batch]
        raw = np.frombuffer(b''.join(x.to_bytes(width,'little') for x in pp),
                            np.uint8).reshape(len(pp),width)
        offsets = ((raw[:,byteidx] >> bitidx) & 1).astype(np.int64) @ C
        for ri in range(0,len(right),65536):
            target = ((-offsets[:,None,:]-right[None,ri:ri+65536,:]) % p) @ powers
            lo = np.searchsorted(keys,target,'left')
            hi = np.searchsorted(keys,target,'right')
            for g,j in zip(*np.nonzero(hi > lo)):
                base = pp[g] | decode(ri+j,R)
                for ix in sort[lo[g,j]:hi[g,j]]:
                    x = base | decode(ix,L)
                    before += 1
                    if x & projection in allowed:
                        out.append(x)
    print(n, p, "free",len(new),"parents",len(parents),
          "modular matches",before,"spaced-compatible",len(out),flush=True)
    return K2, out

seeds = {}
for n in (8266,8267):
    spec = spaced(n)
    K, pp = 1, [0]
    for p in reversed(list(primerange(8147,n-2))):
        K, pp = joined(n,int(p),K,pp,spec)
    print(n,"through 8147; supports", [list(positions(x)) for x in pp[:20]],flush=True)
    shifts = range(n-8264+1)
    center = [4132+s for s in shifts]
    assert all(all(((w>>s)^(w>>(4132+s))) & 1 == 0 for s in shifts) for w in spec[1])
    pp = [x | mask(4132+s for s in shifts if (x >> s) & 1) for x in pp]
    K |= mask(center)
    for p in (4129,4127,4111):
        K, pp = joined(n,p,K,pp,spec)
    seeds[n] = (K,pp)
    print(n,"4111 supports", [list(positions(x)) for x in pp[:30]],flush=True)
```
