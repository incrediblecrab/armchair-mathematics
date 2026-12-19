```python
from math import comb
from functools import cache
from collections import Counter

@cache
def tail(d, j):
    return sum(comb(d, i) for i in range(j+1))

@cache
def A(t, i):
    return tail(t+2*i, i)

def inspect(m, cap):
    stats = Counter()
    examples = []
    left_gains = []
    for p in range(2,cap+1):
        for q in range(2,cap+1):
            P = [2*A(p,i)*A(q,m-i) for i in range(m+1)]
            M = max(P)
            for x in range(m+1):
                k = m-x+1
                a,b = p+2*x,q+2*k-1
                W,L,D = A(p,x),tail(b,k-1),comb(b,k)
                r = comb(b-1,k-1)
                U = W*L + sum(max(comb(a,h)*r, (comb(a-1,h-1) if h else 0)*D) for h in range(x+1))
                B = W*L + D*tail(a-1,x-1)
                assert P[x] == W*(L+r)
                stats["rectangles"] += 1
                if U>M:
                    stats["survive"] += 1
                    stats["winning_split"] += P[x]==M
                    stats["tie_at_M"] += P.count(M)>1
                    examples.append((P.count(M)==1, W*D, p,q,x,k,M,U-M,B-M))
                if B>M:
                    left_gains.append((p,q,x,k,B,M))
    print("slack",2*m+1,dict(stats),"first survivors (ties first):",sorted(examples)[:5],
          "first actual hole-star gains",left_gains[:2], flush=True)

for m in (4,5,6,7,8,10,12,16):
    inspect(m,40)
```
