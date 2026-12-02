```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb

P = 998244353

@cache
def block_data(n, D):
    # Every weight <= D has at most binom(n+D,D) colorings, even
    # without imposing properness. Thus retained digits cannot carry.
    bits = comb(n+D, D).bit_length()
    mask = (1 << (bits*(D+1))) - 1
    z = [1 << (bits*c) for c in range(D+1)]
    g = sum(z)
    edge = [(v*(g-v)) & mask for v in z]
    edge_total = sum(edge) & mask
    middle = [(v*(g-v)**2) & mask for v in z]
    end = [(v*(edge_total-e)) & mask for v,e in zip(z,edge)]
    assert sum(middle) & mask == sum(end) & mask
    return bits, mask, (middle, end)

def coloring_series(w, D):
    bits, mask, blocks = block_data(3*len(w), D)
    h = blocks[int(w[0])]
    for t in w[1:]:
        total = sum(h) & mask
        h = [((total-x)*b) & mask for x,b in zip(h,blocks[int(t)])]
    return sum(h) & mask

def canon(w):
    return min(w,w[::-1])

def reflect(w):
    return w + w[::-1].translate(str.maketrans("01","10"))

def interleave(s,t):
    return s + "".join(c+s for c in t)

def valuation(x, bits):
    return ((x & -x).bit_length()-1)//bits

words = ["".join(w) for k in (2,3,4) for w in product("01",repeat=k) if w != w[::-1]]
for label,transform in (("original",lambda w:w),("reflected",reflect)):
    pairs = set()
    for s,t in product(words,repeat=2):
        u,v = sorted(canon(transform(interleave(s,x))) for x in (t,t[::-1]))
        if u != v:
            pairs.add((u,v))
    rows = defaultdict(list)
    unresolved = []
    checksum = 1
    for u,v in sorted(pairs):
        n = 3*len(u)
        for D in range(n//2+6, n+30, 12):
            bits,mask,_ = block_data(n,D)
            x,y = coloring_series(u,D),coloring_series(v,D)
            if x != y:
                d = valuation(x^y,bits)
                start = valuation(x|y,bits)
                a,b = ((h >> (d*bits)) & ((1<<bits)-1) for h in (x,y))
                assert a != b
                rows[n].append((d-start,d,start,a,b,u,v))
                checksum = checksum*(a-b)**2 % P
                break
        else:
            unresolved.append((u,v))
    print(label, "unresolved",unresolved,"product of squared first coefficient differences mod p",checksum)
    for n,r in sorted(rows.items()):
        print(n,"pairs",len(r),"different minimum weights",sum(a*b==0 and delay==0
               for delay,d,start,a,b,u,v in r),"first differing weight range",
              (min(e[1] for e in r),max(e[1] for e in r)),
              "delay from first support",sorted(Counter(e[0] for e in r).items()))
    allrows = sum(rows.values(),[])
    print("maximum delay example (delay, weight, first support, left count, right count, left word, right word):",
          max(allrows))
    print("smallest-order example:",min(rows[min(rows)]))
```
