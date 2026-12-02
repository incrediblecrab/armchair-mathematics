```python
from collections import Counter
from math import prod
import sympy as sp

q, X = sp.symbols("q X")
# X=q^t. Multiplication by (1-q) takes the first difference.
E = (prod(1-X*q**h for h in (1, 2, 3))
     - q**6*prod(1-X*q**h for h in (-3, -2, -1))) / ((1-q**2)*(1-q**3))
num = (1-q+q**2)*(1+X**3)-q*(X+X**2)
assert sp.cancel((1-q)*E-num) == 0
print("Exact one-step first difference, X=q^t:", num, "divided by (1-q)")

def gaussian(r, s, K):
    p = [1]+[0]*K
    for h in range(1, r+1):
        for k in range(h, K+1):
            p[k] += p[k-h]
        for k in range(K, s+h-1, -1):
            p[k] -= p[k-s-h]
    return p

def residual(m, d, k):
    lo, hi = max(0, (k-d+1)//2), min(m-1, k//6)
    return max(0, hi-lo+1) - int(k%6 == 1 and lo <= (k-1)//6 <= hi)

def restricted(m, c, K):
    # Collect KOH numerators by their common denominator, cancelling one
    # (1-q) per term. Exclude (3^m), which is already in the telescope.
    groups = {}
    for i in range(m):
        for j in range((3*m-3*i)//2+1):
            shift = 6*i+2*j
            if shift > K:
                continue
            ell = 3*m-3*i-2*j
            runs = [(h,n) for h,n in ((3,i),(2,j),(1,ell)) if n]
            row = size = 0
            den, powers = [], []
            for z,(h,n) in enumerate(runs):
                row += n
                size += h*n
                drop = h-(runs[z+1][0] if z+1 < len(runs) else 0)
                width = row*(c+2)-2*size
                assert width >= 0
                for a in range(1, drop+1):
                    den.append(a)
                    powers.append(width+a)
            den.remove(1)
            key = tuple(sorted(den))
            if key not in groups:
                groups[key] = [0]*(K+1)
            p = groups[key]
            mon = [(shift,1)]
            for power in powers:
                mon += [(k+power,-v) for k,v in mon if k+power <= K]
            for k,v in mon:
                p[k] += v
    out = [0]*(K+1)
    for den,p in groups.items():
        for h in den:
            for k in range(h, K+1):
                p[k] += p[k-h]
        for k,v in enumerate(p):
            out[k] += v
    return out

def ceildiv(x,y):
    return -((-x)//y)

def interval_bound(m,c,k):
    # (2^j,1^(3m-2j)): [2j,cj], j>=1.
    J0 = (3*m-1)//2
    n0 = max(0, min(J0,k//2)-max(1,ceildiv(k,c))+1)
    # (3,2^j,1^(3m-3-2j)): [6+2j,c+2+cj].
    # j=0 has the different factor G(2,c-4), also positive on [6,c+2].
    J1 = (3*m)//2-2
    n1 = max(0, min(J1,(k-6)//2)-max(0,ceildiv(k-c-2,c))+1)
    return n0+n1

stats = Counter()
examples = {}
mins = {}
def record(label,x):
    stats[label] += 1
    a = examples.setdefault(label,[])
    if len(a) < 12:
        a.append(x)

for m in range(2,33):
    for c in [*range(5,61),97,128]:
        d = m*c
        M = 3*d//2
        K = min(M,d+2*m-2)
        small = gaussian(3,d,M)
        shared = gaussian(3,d-4*m,M-6*m)
        prev = 0
        for k in range(M+1):
            cur = small[k]-(shared[k-6*m] if k >= 6*m else 0)
            assert cur-prev == residual(m,d,k), (m,c,k)
            prev = cur
        g = restricted(m,c,K)
        big = None
        stats["rectangles"] += 1
        for k in range(c+1,K+1):
            r = residual(m,d,k)
            b = interval_bound(m,c,k)
            assert 0 <= b <= g[k], (m,c,k,b,g[k])
            stats["ranks"] += 1
            x = (m,c,k,r,b,g[k])
            for label,v in (("restricted",g[k]-r),("interval",b-r)):
                if label not in mins or v < mins[label][0]:
                    mins[label] = (v,x)
                if v == 0:
                    record(label+" equality",x)
                if v < 0:
                    record(label+" shortfall",x)
            if g[k] < r:
                if big is None:
                    big = gaussian(3*m,c,K)
                H = (big[k]-big[k-1])-(small[k]-small[k-1])
                record("full margin "+("negative" if H<0 else "nonnegative"),
                       (m,c,k,big[k-1:k+1],small[k-1:k+1],H))
print("Counts:",dict(stats))
print("Minima (margin, (m,c,k,R,interval bound,restricted gain)):",mins)
for label,ex in examples.items():
    print(label,ex)
```
