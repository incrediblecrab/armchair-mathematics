```python
from math import comb
from operator import mul
from functools import cache

@cache
def katona_counts(t, limit):
    K = {t: 1}
    for m in range(t, limit - 1, 2):
        a = (m + t) // 2
        K[m + 2] = 4*K[m] + comb(m, a-1) - comb(m, a)
    return K

def product_bound(n, p, q):
    e = (n-p-q) % 2
    P, Q = katona_counts(p, n-q), katona_counts(q, n-p)
    return max(((P[a] * Q[n-e-a]) << e, a, n-e-a)
               for a in range(p, n-e-q+1, 2))

def experiment(t):
    x = y = t*t
    u, v = t, t+1
    s, n = u+v, x+y+u+v
    grid = [(i,j) for i in range(u+1) for j in range(v+1)]
    weights = [comb(u,i)*comb(v,j) for i,j in grid]
    tail = [0]*(x+2)
    for r in range(x,-1,-1):
        tail[r] = tail[r+1] + comb(x,r)
    A = (x+t)//2
    rows = []
    for h,k in grid:
        self_overlap = max(0,2*h-u) + max(0,2*k-v)
        for d in range(1, min(t,self_overlap)//2+1):
            H = tuple(A-d if i>=h and j>=k else
                      A+max(0,d-max(0,i+h-u)-max(0,j+k-v))
                      for i,j in grid)
            R = tuple(tail[z] for z in H)
            W = tuple(map(mul, weights, R))
            rows.append((sum(W), (d,h,k), W, R[::-1], H))
    rows.sort(key=lambda r: -r[0])
    B, a, b = product_bound(n,t,t)

    def verify(H):
        return min(max(0,H[l]+H[r]-x) + max(0,i+ii-u) + max(0,j+jj-v)
                   for l,(i,j) in enumerate(grid)
                   for r,(ii,jj) in enumerate(grid))

    for label, pool in [('all', rows),
                        ('both_use_both', [r for r in rows if min(r[1][1:])>0])]:
        best, evaluated = -1, 0
        for l,(M,sp,W,_,Hp) in enumerate(pool):
            if M*M <= best << s:
                break
            for r in range(l,len(pool)):
                N,sq,_,R,Hq = pool[r]
                # Harris: one trace count increases, the complemented one decreases.
                # Thus the integer family size is at most M*N / 2**s.
                if M*N <= best << s:
                    break
                score = sum(map(mul,W,R))
                evaluated += 1
                if score > best:
                    best, pair, quotas = score, (sp,sq), (Hp,Hq)
        mins = tuple(map(verify,quotas))
        assert min(mins) >= t
        print("t,n,class,seeds,exact_dots:", t,n,label,len(pool),evaluated,
              "winning_pair:",pair,"certified_minima:",mins,
              "product_active_split:",(a,b),"free:",n-a-b,
              "floor(1e6*best/B):",10**6*best//B,
              "comparison:",(best>B)-(best<B), flush=True)
        if t<=6 or best>B:
            print("exact cardinalities (family, product):",best,B,flush=True)

for t in (2,4,6,8,10,12,14,16):
    experiment(t)
```
