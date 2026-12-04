```python
from itertools import combinations
from math import comb
from random import Random

# Compact k=3 model, with maximal caps and m=2q+s-p-h <= q.
# Exhaust the subfamily with at most TWO distinct thresholds on each side:
# x left thresholds are 0, the other p-x are a; similarly y, h-y, b.
# No order of the rows within either cap is assumed.
def triangular(z):
    return (z+1)*(z+2)//2 if z >= 0 else 0

def rectangle(lx, rx, ly, ry, q):
    if rx < lx or ry < ly:
        return 0
    z, w, h = q-lx-ly, rx-lx+1, ry-ly+1
    return triangular(z)-triangular(z-w)-triangular(z-h)+triangular(z-w-h)

def survivors(q):
    s = (q+1)//2
    raw = 0
    kept = []
    for p in range(1, q+1):
        for h in range(max(1, q+s-p), q+1):
            m = 2*q+s-p-h
            raw += (1+m*(p-1))*(1+m*(h-1))
            for a in range(m+1):
                for b in range(max(0, m-a), m+1):
                    # a+b<m makes the whole union of the caps a blue clique.
                    # Left highs and the first a middle vertices form a clique;
                    # right highs and the last b do likewise.
                    lx, rx = (p,p) if a==0 else (max(1,p+a-q),p-1)
                    ly, ry = (h,h) if b==0 else (max(1,h+b-q),h-1)
                    # All low rows on both sides form a blue clique. A low
                    # left row sees the entire right cap when b<m, and vice versa.
                    if b<m:
                        rx = min(rx,q-h)
                    if a<m:
                        ry = min(ry,q-p)
                    count = rectangle(lx,rx,ly,ry,q)
                    if count:
                        rows = [(p,m,h,a,b,x,y) for x in range(lx,rx+1)
                                for y in range(ly,min(ry,q-x)+1)]
                        assert len(rows)==count
                        kept.extend(rows)
    return raw,kept

def order_certificate(q, data, T, U):
    p,m,h,a,b,x,y = data
    # T, U here are in actual left-to-right vertex order, not depth order.
    n=p+m+h
    def blue(i,j):
        i,j=sorted((i,j))
        if j<p or i>=p+m:
            return True
        if i<p and j>=p+m:
            return T[i]+U[j-p-m]<m
        if i<p:
            return j-p<T[i]
        if j>=p+m:
            return p+m-i<=U[j-p-m]
        return True

    if h==q:
        clique=list(range(p+m,n))
        # The last vertex sees a middle vertex if high, or a low left row if low.
        start=p+m-1 if U[-1] else T.index(0)
    else:
        assert 0<b<m and b+h-y==q
        clique=list(range(p+m-b,p+m))+[p+m+j for j,z in enumerate(U) if z==b]
        start=T.index(0)
    assert len(clique)==q and start<min(clique)
    ordered=[start]+clique
    walk=[]
    left,right=0,q
    while left<=right:
        walk.append(ordered[left])
        left+=1
        if left<=right:
            walk.append(ordered[right])
            right-=1
    assert len(set(walk))==q+1
    assert all(blue(i,j) for i,j in zip(walk,walk[1:]))
    return tuple(i+1 for i in walk)

def words(n, zeroes, high):
    for low in combinations(range(n),zeroes):
        w=[high]*n
        for i in low:
            w[i]=0
        yield w

rng=Random(413)
total_raw=total_survivors=orders=0
for q in range(3,49):
    raw,kept=survivors(q)
    total_raw+=raw
    total_survivors+=len(kept)
    # Check the proposed closed classification rather than assuming it.
    t=q//2
    expected=[] if q%2 else (
        [(q,t,q,t,t,t,t)] +
        [(t+x,q,2*t-x,t,t,x,t-x) for x in range(1,t)])
    assert sorted(kept)==sorted(expected),(q,kept,expected)
    checked=0
    for row in kept:
        p,m,h,a,b,x,y=row
        if q<=10:
            for T in words(p,x,a):
                for U in words(h,y,b):
                    order_certificate(q,row,T,U)
                    checked+=1
            assert comb(p,x)*comb(h,y)>0
        else:
            for _ in range(4):
                T=[0]*x+[a]*(p-x)
                U=[0]*y+[b]*(h-y)
                rng.shuffle(T)
                rng.shuffle(U)
                order_certificate(q,row,T,U)
                checked+=1
    orders+=checked
    if q<=10 or q in (16,24,32,40,48):
        print("q,threshold multisets,pass clique bound,explicit AP orders checked",
              q,raw,len(kept),checked,flush=True)
print("totals",dict(q_range=(3,48),threshold_multisets=total_raw,
      pass_clique_bound=total_survivors,escape_order_obstruction=0,
      explicit_order_certificates=orders),flush=True)
```
