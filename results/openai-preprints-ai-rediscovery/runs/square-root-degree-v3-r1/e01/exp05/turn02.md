```python
from collections import defaultdict, Counter
from fractions import Fraction as Q
from math import comb

# A table on m+1 triples is a nested chain A <= B <= C <= D of
# m-triple slices. In the Newton (binomial) basis its coefficient
# vectors in the new variable are A, B-A, C-2B+A, D-3C+3B-A.
# Encode each old total-degree layer as a signed radix-1024 integer.
# Each individual degree-k difference has abs <= 2^k, so even the
# comparisons of third differences at k <= 7 cannot have false carries.
def chains(rows):
    by7, by76, by765 = defaultdict(list), defaultdict(list), defaultdict(list)
    for i, (_, s, _) in enumerate(rows):
        by7[s[7]].append(i)
        by76[s[7], s[6]].append(i)
        by765[s[7], s[6], s[5]].append(i)
    for i, (A, a, _) in enumerate(rows):
        for j in by7[a[7]]:
            B, b, _ = rows[j]
            if A & B != A: continue
            for k in by76.get((a[7], 2*b[6]-a[6]), ()):
                C, c, _ = rows[k]
                if B & C != B: continue
                key = (a[7], 3*b[6]-2*a[6], 3*c[5]-3*b[5]+a[5])
                for l in by765.get(key, ()):
                    if C & rows[l][0] == C:
                        yield i, j, k, l

T = 1 << 32
w = [comb(3,j)*T**j*(1-T)**(3-j) for j in range(4)]
rows = [(v, (v,0,0,0,0,0,0,0), v) for v in (0,1)]
lens = [1,0,0,0,0,0,0,0]
responses = {}
for m in range(5):
    block = 4**m
    out, count = [], 0
    contrib = [[v*t for _,_,v in rows] for t in w]
    for i,j,k,l in chains(rows):
        count += 1
        val = contrib[0][i]+contrib[1][j]+contrib[2][k]+contrib[3][l]
        if m == 4 and val in responses: continue
        (A,a,_),(B,b,_),(C,c,_),(D,d,_) = [rows[t] for t in (i,j,k,l)]
        bits = A | (B << block) | (C << (2*block)) | (D << (3*block))
        if m == 4:
            responses[val] = bits
            continue
        sig = []
        for u in range(8):
            x = a[u]
            if u>=1:
                x += (b[u-1]-a[u-1]) << (10*lens[u])
            if u>=2:
                x += (c[u-2]-2*b[u-2]+a[u-2]) << (10*sum(lens[u-1:u+1]))
            if u>=3:
                x += (d[u-3]-3*c[u-3]+3*b[u-3]-a[u-3]) << (10*sum(lens[u-2:u+1]))
            sig.append(x)
        out.append((bits,tuple(sig),val))
    print("triples",m+1,"degree <= 7 tables",count,flush=True)
    rows = out
    lens = [sum(lens[max(0,u-3):u+1]) for u in range(8)]

L,U = Q(3,8),Q(2,5)
def decode(x):
    a = []
    for _ in range(8):
        v = (x+T//2)%T-T//2
        a.append(v)
        x = (x-v)//T
    assert x == 0
    return a
def ev(a,p):
    return sum(c*p**i for i,c in enumerate(a))
def controls(b):
    h = [(U-L)**j*sum(b[k]*comb(k,j)*L**(k-j) for k in range(j,7)) for j in range(7)]
    return [sum(h[j]*Q(comb(i,j),comb(6,j)) for j in range(i+1)) for i in range(7)]

counts = Counter()
best = {}
for v,bits in responses.items():
    a = decode(v)
    b = [k*a[k] for k in range(1,8)]
    r,s = ev(a,L),ev(a,U)
    for mode,x,y in [('diagonal',r-L,s-U),('antidiagonal',r+L-1,s+U-1)]:
        if x*y > 0: continue
        counts[mode,'bracket'] += 1
        lb = min(controls(b))
        if mode not in best or lb > best[mode][0]: best[mode] = (lb,a,x,y)
        if lb >= Q(8,3):
            counts[mode,'hit'] += 1
            if counts[mode,'hit'] == 1: print("witness",mode,a,x,y,lb,hex(bits))
print("distinct responses",len(responses),"counts",dict(counts),"best",best)
```
