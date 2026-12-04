```python
from itertools import product
from collections import defaultdict, Counter
from math import comb

n, m = 8213, 4106
A = (-1, 0, 1)
def C(r, k):
    return comb(r, k) if 0 <= k <= r else 0
def row(r, k):
    return ((-1)**k * C(r, k), (-1)**k * C(r-2, k-1))
def sig(xs, ws, p):
    return tuple(sum(x*w[j] for x, w in zip(xs, ws)) % p for j in (0, 1))
def neg(s, p):
    return tuple(-x % p for x in s)
def table(ws, p, alphabet=A):
    out = defaultdict(list)
    for xs in product(alphabet, repeat=len(ws)):
        out[sig(xs, ws, p)].append(xs)
    return out

# Independent coefficient check, including the zero regions between Lucas strips.
b, h = [1], [0, -1]
for k in range(m):
    b.append(-b[-1]*(n-k)//(k+1))
for k in range(1, m):
    h.append(-h[-1]*(n-1-k)//k)
W = list(zip(b,h))
def weights(indices, p):
    return [tuple(x % p for x in W[k]) for k in indices]
for p in (8209, 8191, 8179, 4099, 4093):
    q, r = divmod(n, p)
    for k in range(m+1):
        j, i = divmod(k, p)
        assert all((W[k][t] - (-1)**j*C(q,j)*row(r,i)[t]) % p == 0
                   for t in (0,1))
s2053 = {k: (x+1026)%2053-1026 for k,x in enumerate(b) if x%2053}
assert s2053 == {0:1, 1:-1, 2053:-4, 2054:4, 4106:6}
prefixes = [x for x in product(A, repeat=5)
            if sig(x, weights(range(5), 8209), 8209) == (0,0)]
def midopts(x0, x1, z):
    return tuple((u,v) for u,v in product(A,repeat=2)
                 if x0-x1-4*u+4*v+6*z == 0)
P = [x for x in prefixes if any(midopts(*x[:2], z) for z in A)]
print("8209 prefixes:", len(prefixes), "after 2053:", P)

p = 4099
ws = [row(15,i) for i in range(8)]
L = table(ws[:4], p, range(-4,5))
Ds = [l+r for r in product(range(-4,5), repeat=4)
      for l in L.get(neg(sig(r,ws[4:],p),p), ())]
print("4099 folded D:",len(Ds), sorted(Ds))
triples = {d:[(x,y,z) for x,y,z in product(A,repeat=3) if x-y-2*z == d]
           for d in range(-4,5)}
p = 8191
lo8191 = weights(range(16),p)
tail8191 = table(weights(range(16,23),p),p)
par = weights(range(23),2)
assert not any(x%2 or y%2 for x,y in W[23:])
counts = Counter()
S = []
for pref in P:
    for d in Ds:
        opts = [[(x,y,z) for x,y,z in triples[v]
                 if (i>=5 or x==pref[i])
                 and (i!=7 or midopts(pref[0],pref[1],z))]
                for i,v in enumerate(d)]
        for ts in product(*opts):
            a,c,z = zip(*ts)
            lo = a+c[::-1]
            counts["linked"] += 1
            for ext in tail8191.get(neg(sig(lo,lo8191,p),p),()):
                counts["8191"] += 1
                low = lo+ext
                if sig(low,par,2) == (0,0):
                    S.append((low,z))
print("linked and 8191:",dict(counts),"after both mod 2 rows:",len(S))

# At 4093 only five new low indices and six new central indices are needed.
def extend(S, p, lowlen, highstart, newlowlen, newhighstart):
    oldks = tuple(range(lowlen))+tuple(range(highstart,m+1))
    newks = tuple(range(lowlen,newlowlen))+tuple(range(newhighstart,highstart))
    covered = set(oldks+newks)
    assert all(not(x%p or y%p) for k,(x,y) in enumerate(W) if k not in covered)
    oldw = weights(oldks,p)
    tab = table(weights(newks,p),p)
    a = newlowlen-lowlen
    return [(lo+t[:a],t[a:]+hi) for lo,hi in S
            for t in tab.get(neg(sig(lo+hi,oldw,p),p),())]
for p,l,h0,l2,h2 in [(4093,23,4099,28,4093),(8179,28,4093,35,4093)]:
    S = extend(S,p,l,h0,l2,h2)
    print("after",p,"states",len(S),"distinct low/high:",
          len({lo for lo,hi in S}),len({hi for lo,hi in S}))
print("remaining seeds (low 0..34 | high 4093..4106), up to 24:")
for lo,hi in S[:24]:
    print(''.join('-0+'[x+1] for x in lo),'|',''.join('-0+'[x+1] for x in hi),
          'allowed (a2053,a2054):',midopts(lo[0],lo[1],hi[-1]))
```
