```python
from itertools import product
from math import comb
from fractions import Fraction

def indices(d):
    return [(i,j,k) for i in range(d+1) for j in range(d+1-i)
            for k in range(d+1-i-j)]

def flags(k, full=True):
    pairs = [(u,v) for n,(u,v) in zip(k, [(0,1),(1,2),(2,0)]) for _ in range(n)]
    edges = [(v,h) for h,pair in enumerate(pairs,3) for v in pair]
    flats = {}
    F = [int(not full or not pairs)] + [0]*63
    for f in range(1,1<<len(edges)):
        p = list(range(3+len(pairs)))
        def root(v):
            while p[v] != v:
                v = p[v]
            return v
        rank = 0
        for e,(u,v) in enumerate(edges):
            if (f>>e)&1:
                u,v = root(u),root(v)
                if u != v:
                    p[u] = v
                    rank += 1
        if rank > 6 or any(not ((f>>e)&1) and root(u)==root(v)
                            for e,(u,v) in enumerate(edges)):
            continue
        b = 1<<(rank-1)
        row = [1]+[0]*(b-1)
        s = (f-1)&f
        while s:
            if s in flats:
                sb,prev = flats[s]
                for t,q in enumerate(prev):
                    row[sb+t] += q
            s = (s-1)&f
        flats[f] = b,row
        if not full or all((f>>(2*i))&3 for i in range(len(pairs))):
            for t,q in enumerate(row):
                F[b+t] += q
    return F

def transform(F):
    h = F.copy()
    for b in (1,2,4,8,16,32):
        for m in range(64):
            if m&b:
                h[m] -= h[m^b]
    g = [0]*4
    for s in range(32):
        if not s&(s<<1):
            g[s.bit_count()] += h[63^s]
    return tuple(g)

K = indices(6)
Fs = {k: flags(k) for k in K if tuple(sorted(k))==k}
G = {k: transform(Fs[tuple(sorted(k))]) for k in K}
def weight(n,k):
    return comb(n[0],k[0])*comb(n[1],k[1])*comb(n[2],k[2])
def gamma(n):
    w = [weight(n,k) for k in K]
    return tuple(sum(q*G[k][j] for q,k in zip(w,K)) for j in range(4))
def disc(g):
    d,c,b,a=g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
def chow(g):
    return tuple(sum(g[j]*comb(6-2*j,i-j) for j in range(4) if 0<=i-j<=6-2*j)
                 for i in range(7))

n = (2,2,2)
assert flags(n,False) == [sum(weight(n,k)*Fs[tuple(sorted(k))][t] for k in K)
                          for t in range(64)]
print("gamma templates", sorted((k,G[k]) for k in Fs), flush=True)
for n in [(2,2,2),(2,2,10),(2,10,100),(10,10,10)]:
    g = gamma(n)
    print(n, "gamma",g,"H*",chow(g),"disc",disc(g),flush=True)

# Vandermonde translation to products of binom(n_i-2,k_i).
B = {}
for k in K:
    row = [0]*4
    for e in product(range(3),repeat=3):
        h = tuple(i+j for i,j in zip(k,e))
        if h in G:
            w = weight((2,2,2),e)
            for j in range(4):
                row[j] += w*G[h][j]
    B[k] = tuple(row)
for n in [(2,2,2),(3,7,9)]:
    assert gamma(n)==tuple(sum(weight(tuple(z-2 for z in n),k)*B[k][j]
                               for k in K) for j in range(4))
print("shifted gamma minima",tuple(min(g[j] for g in B.values()) for j in range(4)))

def scaled(g,t):
    p,q = t.as_integer_ratio()
    return ((g[3]*p+g[2]*q)*p+g[1]*q*q)*p+g[0]*q**3

probes = {Fraction(-p,q) for p in range(1,21) for q in range(1,101)}
pos,neg = [],[]
for t in probes:
    vals=[scaled(g,t) for g in B.values()]
    if min(vals)>0: pos.append(t)
    if max(vals)<0: neg.append(t)
pairs=[(u,v) for u in pos for v in neg if u<v]
if pairs:
    u,v=min(pairs,key=lambda pair:sum(abs(t.numerator)+t.denominator for t in pair))
    for t in (u,v):
        vals=[scaled(g,t) for g in B.values()]
        print("separator",t,"scaled coefficient extrema",min(vals),max(vals),
              "constant",scaled(B[(0,0,0)],t),flush=True)

# The discriminant has total degree <=24, so all Newton coefficients
# on the unbounded shifted orthant come from this one finite simplex.
D=indices(24)
cache={}
for ordered in (False,True):
    coeff={}
    for i,j,k in D:
        n=(2+i,2+i+j,2+i+j+k) if ordered else (2+i,2+j,2+k)
        n=tuple(sorted(n))
        if n not in cache: cache[n]=disc(gamma(n))
        coeff[i,j,k]=cache[n]
        if cache[n]<0:
            print("COUNTEREXAMPLE",n,gamma(n),chow(gamma(n)),cache[n],flush=True)
            raise SystemExit
    for axis in range(3):
        for base in D:
            if base[axis]: continue
            keys=[]
            h=list(base)
            while tuple(h) in coeff:
                keys.append(tuple(h))
                h[axis]+=1
            r=[coeff[k] for k in keys]
            for k in keys:
                coeff[k]=r[0]
                r=[v-u for u,v in zip(r,r[1:])]
    print("discriminant Newton certificate","ordered" if ordered else "ordinary",
          "terms",len(coeff),"constant",coeff[0,0,0],"min",min(coeff.values()),
          "max",max(coeff.values()),"negative",sum(z<0 for z in coeff.values()),
          "zero",sum(z==0 for z in coeff.values()),flush=True)
    if min(coeff.values())>=0: break
```
