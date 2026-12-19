```python
from math import comb

def elementary(xs, k):
    v = [1] + [0]*k
    for x in xs:
        for j in range(k, 0, -1):
            v[j] += x*v[j-1]
    return v

def data(r, e):
    s = r+e
    a = [*range(s-1, s+r-2), *range(r-1, r+s-1)]
    b = list(range(-1, r+s-2))
    c1 = list(range(-2, s-2))
    c2 = list(range(-1, r-2))
    c = c1+c2
    assert len(a) == len(b) == len(c) == r+s-1
    assert all(x >= y for x,y in zip(sorted(a), sorted(map(abs,b))))
    assert all(x >= 2*y for x,y in zip(sorted(a), sorted(map(abs,c))))
    A,B,C,D,E,Babs = [elementary(z,10) for z in
                      (a,b,c,c1[:-1]+c2,c1+c2[:-1],list(map(abs,b)))]
    high = [A[k]-4*B[k]+3*C[k]+(r*s*(D[k-1]+E[k-1]) if k else 0)
            for k in range(10)]
    assert high[:3] == [0,0,0]
    return high[3:] + [A[10]-8*Babs[10]]

def differences(y):
    out = []
    while y:
        out.append(y[0])
        y = [v-u for u,v in zip(y,y[1:])]
    return out

# Each elementary symmetric e_k here is polynomial in r of degree <= 2k:
# its j-th power sum is a sum of powers over integer intervals, degree <= j+1.
# Newton differences therefore certify inequalities for every integer r >= 6.
for e in (0,1):
    xs = [data(r,e) for r in range(6,34)]
    for k,ys in zip(range(3,11),zip(*xs)):
        ds = differences(list(ys))
        assert not any(ds[2*k+1:])
        ds = ds[:2*k+1]
        print("parity",e,"k",k,"at r=6",ds[0],
              "min Newton coefficient",min(ds),
              "negative indices",[j for j,x in enumerate(ds) if x<0])
        if k in (3,10):
            print("  Newton coefficients:",ds)
        assert all(sum(x*comb(r-6,j) for j,x in enumerate(ds) if j<=r-6)
                   == data(r,e)[k-3] for r in (35,60))

# For k>=10 the absolute contribution of the two reciprocal terms and
# 3*A2 relative to e_k(a) is <= (3+5*k*k)/2**k < 1/2.
# The other subtractand is <= 4*e_10(|b|)/e_10(a) by Newton inequalities.
assert 2*(3+5*10**2) < 2**10
print("tail bound at k=10:",(3+5*10**2),"/",2**10)
```
