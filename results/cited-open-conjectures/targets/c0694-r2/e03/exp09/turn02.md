```python
from itertools import combinations
from collections import Counter

F = range(25)
T = list(combinations(F, 2))
def mul(x, y):
    a,b,c,d = x%5,x//5,y%5,y//5
    return (a*c+2*b*d)%5 + 5*((a*d+b*c)%5)
def sub(x, y):
    return (x%5-y%5)%5 + 5*((x//5-y//5)%5)

S = {mul(x,x) for x in range(1,25)}
P = {mul(x,x) for x in S}
inv = {x: next(y for y in F if mul(x,y)==1) for x in range(1,25)}
norm = {}
for u in F:
    for v in F:
        if u == v:
            continue
        d = sub(v,u)
        h = 1 if d in S else 5
        s = mul(d,inv[h])
        table = bytes(mul(sub(y,u),inv[s]) for y in F) + bytes(231)
        norm[u,v] = table, int(h==5), int(s not in P)

digit = []
paritymask = 0
j = 1
for i in range(1,22):
    bits = [0]
    for d in range(1,23-i):
        bits.append(1<<j)
        if d%2:
            paritymask |= 1<<j
        j += 1
    digit.append(bits)
assert j == 232
masks = (1, paritymask, 1<<232, paritymask<<232)

def features(g):
    g = bytearray(g)
    out = []
    for i,j in T:
        g[i],g[j] = g[j],g[i]
        tab,h,a = norm[g[23],g[24]]
        p = g[:23].translate(tab)
        k = p.index(min(p))
        p = p[k:]+p[:k]
        seen = 1<<p[22]
        w = 1
        for k in range(21,0,-1):
            b = 1<<p[k]
            w |= digit[k-1][(seen & (b-1)).bit_count()]
            seen |= b
        out.append((w<<(232*h),a))
        g[i],g[j] = g[j],g[i]
    return out

def swap(g,i,j):
    x = list(g)
    x[i],x[j] = x[j],x[i]
    return x

def row(g):
    w = a = 0
    for v,b in features(g):
        w ^= v
        a ^= b
    assert a == 0 and all((w&m).bit_count()%2==0 for m in masks)
    return w

def add(x,B):
    while x:
        k = x.bit_length()-1
        if k not in B:
            B[k] = x
            return
        x ^= B[k]

def groups(fs,B):
    piv = sorted(B,reverse=True)
    ans = Counter()
    for x,a in fs:
        for i in piv:
            if x>>i & 1:
                x ^= B[i]
        ans[x,a] += 1
    return sorted(ans.values(),reverse=True)

def sorted_tail(h):
    return [v for v in F if v not in (0,h)] + [0,h]

bases = [list(F),sorted_tail(1),sorted_tail(5)]
for power in (7,11,13,17,19,23):
    def fp(x):
        y = 1
        for _ in range(power):
            y = mul(x,y)
        return y
    p = list(map(fp,F))
    if sum(p[i]>p[j] for i,j in T)%2:
        p = swap(p,0,1)
    bases.append(p)

test = [features(swap(p,0,1)) for p in bases[:3]]
B = {}
for block,p in enumerate(bases):
    assert len(set(p)) == 25 and sum(p[i]>p[j] for i,j in T)%2==0
    for i,j in T:
        add(row(swap(p,i,j)),B)
    sizes = [groups(fs,B) for fs in test]
    print("base",block,"cumulative rank",len(B),
          "largest forced-equal groups", [s[0] for s in sizes])
    if len(B)==460:
        print("all multiplicities at (0 1):",sizes[0])
        break

# Independently count the actual two possible bit imbalances if the
# kernel consists of the four displayed masks.
fs = test[0]
print("non-fourth-power offset counts, indexed by the two constant bits:")
for c0 in (0,1):
    for c1 in (0,1):
        m = c0 | (c1<<232)
        print(c0,c1,sum(((w&m).bit_count()%2)^a for w,a in fs))
print("digit-parity masks vanish pointwise at test row:",
      all((w&m).bit_count()%2==0 for w,a in fs for m in (masks[1],masks[3])))
```
