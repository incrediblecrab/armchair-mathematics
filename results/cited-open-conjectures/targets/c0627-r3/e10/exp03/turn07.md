```python
from itertools import combinations
from collections import defaultdict
from math import comb
import numpy as np

I = np.arange(4096, dtype=np.int32)
E = [4**i for i in range(6)]
c = sum(E)
def add(x,y):
    return x ^ y ^ ((x & y & 0x555) << 1)
def neg(x):
    return x ^ ((x & 0x555) << 1)
def coords(x):
    return tuple((int(x) >> (2*i)) & 3 for i in range(6))
def seed(reps):
    return [v for g,m in zip(reps,(3,3,3,3,2,2))
            for v in (g,c-g) for _ in range(m)]
def dp(S):
    a = np.zeros((29,4096),dtype=np.int64)
    a[0,0] = 1
    for v in S:
        a[1:] += a[:-1][:,add(I,neg(v))]
    assert all(int(r.sum()) == comb(len(S),j) for j,r in enumerate(a))
    return a

a = dp(seed([0]+E[:5]))

# Quantitative bound at the actual threshold for invertible seeds. Write
# s for the sum of all 13 additions. Count subsets using all 13 additions,
# singles and their complements, pairs and their complements, and quartets
# of identical terms and their complements. These seven sizes are distinct.
# Relax by ignoring the constraint sum(U)=s and ignoring cross-site pairs
# except those involving one distinguished term. All omitted counts are >=0.
ii = np.arange(13, dtype=np.int64)[:,None]
quart = np.array([comb(i,3) for i in range(14)],dtype=np.int64)
def cheapest(mat,n):
    return int(np.partition(mat.ravel(),n-1)[:n].sum())
bound = 250000
for s in np.argsort(a[17]):
    s = int(s)
    top = int(a[17,s])
    if top >= bound:
        break
    single = a[5] + a[16,add(s,neg(I))]
    pair = a[6] + a[15,add(s,neg(I))]
    diag = pair[add(I,I)]
    four = int(a[8,0]+a[13,s])
    # Marginal cost of copy i+1 at the same site, ignoring cross-site pairs.
    marg = single + ii*diag + quart[:13,None]*four
    if top+cheapest(marg,13) >= bound:
        continue
    for x in I[13*single+top < bound]:
        base = top+int(single[x])
        if top+13*int(single[x]) >= bound:
            continue
        # Choose x cheapest in U, breaking ties by site index.
        y = I[(single > single[x]) | ((single == single[x]) & (I >= x))]
        pos = np.flatnonzero(y==x)[0]
        v = (single[y]+pair[add(x,y)] + ii[:12]*diag[y]
             + quart[:12,None]*four)
        v[:,pos] += (quart[1:13]-quart[:12])*four
        bound = min(bound,base+cheapest(v,12))
print("invertible seed: certified lower bound on N28 alone, 13 arbitrary additions:",bound,flush=True)

# For singular images count 28-zeros using quotient-zero subsets J of the
# 13 additions. Each such J of size j supplies at least low[j] witnesses.
# Every m-subset contains one such J with m+1-D <= j <= m, by maximality.
# Each J is contained in at most C(13-j,m-j) of the m-subsets.
P = list(combinations(range(6),2))
sep,ann = {},{}
for r in range(1,32):
    sep[r] = sum(1<<j for j,(u,v) in enumerate(P) if ((r>>u)^(r>>v))&1)
    dot = sum((I[:1024]>>(2*i))&3 for i in range(5) if r>>i&1)
    ann[r] = int.from_bytes(np.packbits(dot%4==0,bitorder="little").tobytes(),"little")
kernels = {}
for d in range(3,6):
    for rows in combinations(range(1,32),d):
        p,bits = 0,(1<<1024)-1
        for r in rows:
            p |= sep[r]
            bits &= ann[r]
        if p==(1<<len(P))-1:
            kernels.setdefault(bits,rows)
quant = defaultdict(list)
for bits,rows in kernels.items():
    K = np.flatnonzero(np.unpackbits(
        np.frombuffer(bits.to_bytes(128,"little"),dtype=np.uint8),bitorder="little"))
    if len(K)==1:
        continue
    exp = 4 if np.any(add(K,K)) else 2
    D = {(2,2):2,(4,2):3,(4,4):4,(8,4):5,(16,4):7}[len(K),exp]
    rep = np.min(add(I[:,None],K),axis=1)
    fibers = add(I[I==rep,None],K)
    assert fibers.size==4096
    low = a[4:18, fibers].sum(axis=2).min(axis=1)
    def certified(m,j):
        num = comb(13,m)*int(low[j])
        den = comb(13-j,m-j)
        return (num+den-1)//den
    val,m = max((min(certified(m,j) for j in range(max(0,m+1-D),m+1)),m)
                for m in range(1,14))
    quant[len(K),exp].append((val,m,rows))
print("order, exponent, kernel count, least and greatest certified N28 floor, weakest-case (m,rows):")
for key,vals in sorted(quant.items()):
    print(*key,len(vals),min(vals)[0],max(vals)[0],min(vals)[1:])
print("all normalized seeds: common N28 lower bound at inner length 45:",
      min([bound]+[v[0] for vals in quant.values() for v in vals]),flush=True)

# Finish the explicit length-37 near miss with eight copies of any one
# group element. Evaluate the unrestricted full coefficient for every
# filler and target, aggregating the binomial update by residue modulo 4.
S = seed([0,E[0],E[1],E[2],E[0]+E[1],E[0]+E[2]])+[E[3]]*3+[E[4]]*2
b = dp(S)
def blocks(k):
    return [sum(comb(8,j)*b[k-j] for j in range(r,9,4)) for r in range(4)]
p,u = blocks(28),blocks(24)
best,count = None,0
for x in range(4096):
    shifts = (0,neg(x),add(x,x),x)
    n = sum(int(v[z]) for v,z in zip(p,shifts))
    layer = sum(v[add(I,z)] for v,z in zip(u,shifts))
    low = int(layer.min())
    t = int(layer.argmin())
    if best is None or n+low < best[0]:
        best = n+low,n,low,x,t
        count = 0
    if n+low == best[0]:
        count += int(np.count_nonzero(layer==low))
v,n,low,x,t = best
check = dp(S+[x]*8)
assert int(check[28,0])==n and int(check[24,t])==low
print("length-49 near-miss completions: #cases, minimum N28(S49), inner N28, inner N24(t), filler, t, #ties:",
      4096**2,v,n,low,coords(x),coords(t),count)
```
