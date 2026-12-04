```python
from math import comb, prod
from functools import lru_cache
from itertools import product
from collections import Counter

@lru_cache(None)
def layers(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0, i-d+1):i+1]) for i in range(len(c)+d-1)]
    return tuple(c)

@lru_cache(None)
def mac(v, i):
    t = 0
    for j in range(i, 0, -1):
        if not v:
            break
        a = j
        while comb(a+1, j) <= v:
            a += 1
        v -= comb(a, j)
        t += comb(a+1, j+1)
    return t

def at(h, i):
    return h[i] if 0 <= i < len(h) else 0

def dual(h, ds):
    c = layers(ds)
    return tuple(c[i]-at(h,len(c)-1-i) for i in range(len(c)))

def fits(h, ds):
    if len(h) > len(layers(ds)):
        return False
    z = dual(h, ds)
    return min(z) >= 0 and (not any(z) or
        (z[0] == 1 and (len(z) < 2 or z[1] <= len(ds)) and
         all(z[i+1] <= mac(z[i],i) - (z[i]>0 and i>=max(ds)-1)
             for i in range(1,len(z)-1))))

def profiles(n):
    def rec(h):
        q = next((i for i in (2,3) if at(h,i)<comb(n+i-1,i)),4)
        if fits(h, (q,)+(4,)*(n-1)):
            yield h
        i = len(h)-1
        for v in range(1,1+min(27-sum(h),mac(h[-1],i)-(i>=3))):
            yield from rec(h+(v,))
    yield from rec((1,n))

P = [(), (1,)] + [h for n in range(1,5) for h in profiles(n)]
def emb(h): return at(h,1)
def g(h,k): return sum(h[k+1:])

# A trace in a hyperplane has at most three active variables after reduction.
badtrace = [h for h in P if emb(h)<=3 and g(h,5)>=2]
for h in badtrace:
    n_cubics = comb(5,3)-h[3]
    assert n_cubics>=4 and h[2]==6
    # Height >= 2 gives a (3,3,4) CI. At height one the >=4 cubics
    # have a common linear factor L, since a quadratic has only 3 linear multiples.
    # (I:L)_2 has >=n_cubics quadrics; A/LA is a binary quartic quotient.
    col5 = max(at(b,5) for b in P if emb(b)<=3 and at(b,2)<=6-n_cubics)
    tr6 = layers((4,4))[6]
    print("ternary",h,"(3,3,4) dual",dual(h,(3,3,4)),
          "passes link",fits(h,(3,3,4)),"common-factor cap on h6",col5+tr6)
    assert not fits(h,(3,3,4)) and col5+tr6 < h[6]

T = [h for h in P if emb(h)<=3 and h not in badtrace]
print("minimum trace length with g(5)=1:",min(sum(h) for h in T if g(h,5)==1))
print("max possible g_trace(5)+g_res(4) for large traces, by length:",
      [(t,max(g(c,5)+g(b,4) for c in T for b in P if sum(c)==t and sum(b)==27-t))
       for t in range(13,28)])

# For a hyperplane containing the plane or quadric cubic-base component,
# retain the saturated trace/residual inequality, not an equality assumption.
for cap in (8,2):
    splits = [(c,b) for c in T for b in P if sum(c)+sum(b)==27
              and sum(b[:3])<=cap and g(c,5)+g(b,4)>=2]
    print("residual H(2) cap",cap,"surviving trace lengths",
          sorted({sum(c) for c,b in splits}))
    B = sorted({b for c,b in splits if emb(b)==4})
    print("nondegenerate residuals (length,h2,h3,quadrics):",
          sorted({(sum(b),b[2],b[3],15-sum(b[:3])) for b in B}))
    if splits:
        print("smallest alternative hyperplane trace:",
              min(sum(b) if emb(b)<4 else sum(b)-4 for c,b in splits))
    assert all(emb(b)<4 or (b[2:4]==(3,4) and mac(3,2)==4) for c,b in splits)

for ds,e in [((2,3,3,4),2),((2,2,3,4),2)]:
    print("link",ds,"length",prod(ds),"socle",sum(d-1 for d in ds),
          "H_CI(2)",sum(layers(ds)[:e+1]))

# Equality model: an affine lower Cartesian set with the following
# exponent/index vectors, in a 2 x 4 x 4 x 4 grid.
D = [(u,i,j,0) for u,i,j in product(range(2),range(4),range(4))
     if u==0 or (j<=2 and (i,j)!=(3,2))]
assert all(tuple(x-(s==k) for s,x in enumerate(v)) in D
           for v in D for k in range(4) if v[k])
print("equality grid subset length, layers, H(5):",len(D),
      sorted(Counter(map(sum,D)).items()),sum(sum(v)<=5 for v in D))
```
