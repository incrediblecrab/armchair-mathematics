```python
from functools import cache
from fractions import Fraction as Q
from math import comb

def lin(k, terms):
    out = [0]*(k//2+1)
    for c,p in terms:
        for i,v in enumerate(p):
            out[i] += c*v
    return tuple(out)

@cache
def seg(k):
    return tuple((-1)**i*comb(k-i,i) for i in range(k//2+1))

@cache
def mul(p,q):
    out = [0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j] += a*b
    return tuple(out)

@cache
def boolean(k):
    if not k:
        return (1,)
    return lin(k, ((comb(k,a)*(-1)**(k-a+1),mul(seg(k-a),boolean(a)))
                   for a in range(k)))

@cache
def whole(s,h,j):
    k = s+j
    return lin(k, [(comb(h,a)*comb(j,b)*(-1)**(k-a-b+1),
                    mul(seg(k-a-b),boolean(a+b)))
                   for a in range(s) for b in range(j+1)]
               + [(comb(j,b)*(-1)**(j-b+1),mul(seg(j-b),whole(s,h,b)))
                  for b in range(j)])

@cache
def ordinary(r,k):
    return tuple((-1)**(r-k+1)*v for v in mul(seg(r-k-1),boolean(k)))

@cache
def uniform(r,n):
    return lin(r-1, ((comb(n,k),ordinary(r,k)) for k in range(r)))

@cache
def slice_(r,s,h,j):
    return lin(r-1, [((-1)**(r-s-j+1),mul(seg(r-s-j-1),whole(s,h,j)))]
               + [(-comb(h,a),ordinary(r,a+j)) for a in range(s,min(h,r-j-1)+1)])

def endpoint(r,s,u,v):
    h,m = s+1+u,r-s+v
    n = h+m
    N = comb(n,r-1)
    W = sum(comb(h,a)*comb(m,r-1-a) for a in range(s,min(h,r-1)+1))
    delta = lin(r-1, ((comb(m,j),slice_(r,s,h,j)) for j in range(r-s)))
    return tuple(W*a+N*b for a,b in zip(uniform(r,n),delta))

def diff(v,w):
    return tuple(a-b for a,b in zip(v,w))

def forward(row):
    while row:
        yield row[0]
        row = [diff(b,a) for a,b in zip(row,row[1:])]

# E = W U + N Delta has total degree <= 2(r-1) in (u,v).
# Compute the complete shifted binomial expansion, plus an extra shell as a check.
def coeffs(r):
    D = 2*(r-1)
    for s in range(1,r):
        rows = [list(forward([endpoint(r,s,u,v) for v in range(D+2-u)]))
                for u in range(D+2)]
        weights = {}
        for j in range(D+2):
            for i,p in enumerate(forward([row[j] for row in rows if len(row)>j])):
                if i+j>D:
                    assert not any(p), (r,s,i,j,p)
                else:
                    weights[i,j]=p
                    yield (s,i,j),p
        u,v = 79,113
        assert endpoint(r,s,u,v)==lin(r-1, ((comb(u,i)*comb(v,j),p)
                                           for (i,j),p in weights.items()))
    # Include the unused packing weight times U, allowing n=r.
    for i,p in enumerate(forward([uniform(r,r+a) for a in range(r+1)])):
        if i==r:
            assert not any(p)
        else:
            yield (0,i,0),p

cuts = {
    6: [Q(-1,6)],
    7: [Q(-1),Q(-1,16)],
    8: [Q(-1,3),Q(-1,35)],
    9: [Q(-2),Q(-1,6),Q(-1,75)],
    10:[Q(-2,3),Q(-1,10),Q(-1,150)],
    11:[Q(-3),Q(-1,3),Q(-1,18),Q(-1,300)],
    12:[Q(-1),Q(-1,5),Q(-1,30),Q(-1,650)]
}
assert uniform(3,4)==(3,5) and uniform(6,6)==(1,52,136)

def signed(p,t,index):
    d=len(p)-1
    if t=="lead": return p[-1]
    if t=="const": return p[0]
    a,b=t.numerator,t.denominator
    return (-1)**(d-index-1)*sum(c*a**i*b**(d-i) for i,c in enumerate(p))

for r in range(6,13):
    weights=list(coeffs(r))
    print("rank",r,"coefficient vectors",len(weights),
          "identically zero",sum(not any(p) for key,p in weights),flush=True)
    for index,t in list(enumerate(cuts[r]))+[(-1,"lead"),(-1,"const")]:
        values=[(signed(p,t,index),key) for key,p in weights]
        bad=[pair for pair in values if pair[0]<0]
        zero=sum(v==0 for v,key in values)
        # Strict positivity at (0,0) for every cap rank, and at n=r for U.
        strict=min(v for v,(s,i,j) in values if i==j==0)
        print(str(t),"positive/zero/negative",(len(values)-zero-len(bad),zero,len(bad)),
              "min base coefficient",strict,"first negative",bad[:1],flush=True)
```
