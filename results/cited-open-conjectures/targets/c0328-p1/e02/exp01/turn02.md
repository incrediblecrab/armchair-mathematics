```python
from functools import cache

@cache
def G(r, s, K):
    p = [1] + [0]*K
    for h in range(1, r+1):
        for k in range(h, K+1):
            p[k] += p[k-h]
        for k in range(K, s+h-1, -1):
            p[k] -= p[k-s-h]
    return tuple(p)

def gains(m, c, k):
    out = {}
    for i in range(m):
        for j in range((3*m-3*i)//2+1):
            ell = 3*m-3*i-2*j
            t = k-6*i-2*j
            if t < 0:
                continue
            runs = [(h,n) for h,n in ((3,i),(2,j),(1,ell)) if n]
            p = [1] + [0]*t
            row = size = 0
            for z,(h,n) in enumerate(runs):
                row += n
                size += h*n
                drop = h-(runs[z+1][0] if z+1<len(runs) else 0)
                f = G(drop,row*(c+2)-2*size,t)
                p = [sum(p[a]*f[b-a] for a in range(b+1)) for b in range(t+1)]
            out[i,j,ell] = p[t]-(p[t-1] if t else 0)
    return out

def ceildiv(x,y):
    return -((-x)//y)

def base(m,c,k):
    A, B = (3*m-1)//2, 3*m//2-2
    n0 = max(0,min(A,k//2)-max(1,ceildiv(k,c))+1)
    n1 = max(0,min(B,(k-6)//2)-max(0,ceildiv(k-c-2,c))+1)
    return n0+n1

def R(m,c,k):
    lo,hi = max(0,ceildiv(k-m*c,2)), min(m-1,k//6)
    return max(0,hi-lo+1)-int(k%6==1 and lo<=(k-1)//6<=hi)

# On [9,(B+2)c-2] the i=1, j>=1 summands supply at least
# one *additional* gain beyond the two-family interval bound.
# Extract exact certificates at the low ranks and the exceptional high rank.
for m,c,k in ([(m,c,k) for m in (2,3) for c in range(5,8)
                         for k in range(c+1,9)] + [(3,5,19)]):
    gg = gains(m,c,k)
    r = R(m,c,k)
    big, small = G(3*m,c,k)[-2:], G(3,m*c,k)[-2:]
    print((m,c,k), "R/base/restricted:", (r,base(m,c,k),sum(gg.values())),
          "adjacent big/small:", big, small,
          "extra partition gain:", gg.get((2,1,1)) if k==19 else gg.get((0,3,0)))
    assert sum(gg.values()) > r

# Check the analytic split for the base bound, and the proposed interval
# surplus against individual exact KOH factors at every rank in a small box.
N = 0
for m in range(2,17):
    A,B = (3*m-1)//2, 3*m//2-2
    for c in range(5,31):
        d = m*c
        K = d+2*m-2
        extra = [0]*(K+1)
        for j in range(1,B+1):
            start = 6+2*j
            x,y = c-4,c-4+(c-2)*j
            for k in range(start,min(K,start+x+y)+1):
                t = k-start
                coeff = min(t,x)-max(0,t-y)+1
                extra[k] += coeff-int(k <= (j+1)*c+2)
        for k in range(c+1,K+1):
            b,r = base(m,c,k),R(m,c,k)
            if k <= 3*m+1:
                lower = k//2-ceildiv(k,c)+1
            else:
                lower = 3*m-ceildiv(k,c)-ceildiv(k-2,c)
            assert b >= lower >= r, (m,c,k,b,lower,r)
            assert extra[k] >= int(9 <= k <= (B+2)*c-2)
            if k >= 9 and k > (B+2)*c-2:
                assert (m,c,k) == (3,5,19)
            N += 1
print("Ranks checking piecewise bound and surplus:",N)
```
