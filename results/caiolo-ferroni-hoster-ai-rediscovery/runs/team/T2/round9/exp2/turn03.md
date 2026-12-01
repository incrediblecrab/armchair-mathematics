```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, isfinite
import numpy as np

# At fixed N, do the roots of g(-t) move right when a side vertex is
# moved into the clique, or when the two independent sides are balanced?
NMAX = 40
W = (factorial(NMAX)*factorial(NMAX-1)).bit_length()
B = 1 << W
P = {(0,0,1): 1}

@cache
def S(n,k):
    if k < 0 or k > n:
        return 0
    return int(k == 0) if not n else k*S(n-1,k)+S(n-1,k-1)

@cache
def L(n,h,k):
    if k < 0 or k > n:
        return 0
    return int(k == 0) if not n else (h+k)*L(n-1,h,k)+L(n-1,h,k-1)

@cache
def blocks(a,b,c):
    out = Counter()
    for h in range(c+1):
        for j in range(min(a,b)+1):
            v = S(c,h)*L(a,h,j)*L(b,h,j)*factorial(j)
            if v:
                out[h+j] += v
    return tuple(out.items())

@cache
def canon(a,b,c):
    if a == 1:
        a,c = 0,c+1
    if b == 1:
        b,c = 0,c+1
    return min(a,b),max(a,b),c

def graphs(n):
    yield 0,0,n
    for b in range(2,n):
        yield 0,b,n-b
    for a in range(2,n//2+1):
        for b in range(a,n-a+1):
            yield a,b,n-a-b

def polynomial(a,b,c):
    n = a+b+c
    rows = [0]*n
    for i in range(a+1):
        for j in range(b+1):
            choices = comb(a,i)*comb(b,j)
            for k,v in blocks(a-i,b-j,c):
                q = i+j+k
                if q < n:
                    rows[q] += choices*v*P[canon(i,j,k)]
    y = (-1)**(n-1)*((B-1) << (W*(n-1)))
    for q in range(1,n):
        d = n-q
        y -= (-1)**d*((rows[q] << (W*(d+1)))-rows[q])
    packed,rem = divmod(y,B-1)
    assert not rem
    P[a,b,c] = packed
    p = n-2
    g = []
    for j in range(p//2+1):
        h = (packed >> (W*j)) & (B-1)
        g.append(h-sum(g[k]*comb(p-2*k,j-k) for k in range(j)))
    assert min(g) > 0
    return tuple(g)

def sign(g,u,s):
    # Evaluate g(-u/2^s) with integer arithmetic.
    v = g[-1]
    for j,h in enumerate(reversed(g[:-1]),1):
        v = (h << (s*j))-u*v
    return (v > 0)-(v < 0)

def isolate(g,n):
    m = len(g)-1
    s = n+55
    guesses = sorted(abs(z) for z in np.roots(np.array(g[::-1],dtype=float)))
    brackets = []
    for j,x in enumerate(guesses):
        if not isfinite(x):
            break
        center = int(float(x)*(1 << s))
        for bits in (43,38,33,28,23,18,13,8):
            radius = max(2,center >> bits)
            lo,hi = center-radius,center+radius
            if (lo > (brackets[-1][1] if brackets else 0)
                    and sign(g,lo,s) == (-1)**j and sign(g,hi,s) == (-1)**(j+1)):
                brackets.append((lo,hi))
                break
        else:
            break
    if len(brackets) != m:
        brackets = []
        prev,sgn = 0,1
        for e in range(-n-20,14):
            for k in range(32,64):
                u = k << (s+e-5)
                new = sign(g,u,s)
                if new and new != sgn:
                    brackets.append((prev,u))
                if new:
                    prev,sgn = u,new
        assert len(brackets) == m, (n,m,len(brackets))
    return brackets

def refine(g,ab,s,j):
    a,b = ab
    mid = (a+b)//2
    v = sign(g,mid,s)
    if not v:
        return mid,mid
    return (mid,b) if v == (-1)**j else (a,mid)

def compare(g,ab,j,h,cd,k,s):
    a,b = ab
    c,d = cd
    while not (b < c or d < a):
        if b-a <= 1 and d-c <= 1:
            return 0
        if b-a > 1:
            a,b = refine(g,(a,b),s,j)
        if d-c > 1:
            c,d = refine(h,(c,d),s,k)
    return 1 if b < c else -1

counts = Counter()
examples = {}
extreme_failures = {}
global_gap = None
for n in range(2,NMAX+1):
    gs,br = {},{}
    for a,b,c in graphs(n):
        g = polynomial(a,b,c)
        if a >= 2:
            gs[a,b,c] = g
            br[a,b,c] = isolate(g,n)
    if not gs:
        continue
    s = n+55
    m = (n-2)//2
    low,high = (2,n-2,0),(2,2,n-4)
    for key,g in gs.items():
        a,b,c = key
        targets = []
        if a >= 3:
            targets.append(("smaller-side to clique",(a-1,b,c+1)))
        if b >= 3 and b > a:
            targets.append(("larger-side to clique",(a,b-1,c+1)))
        if b >= a+2:
            targets.append(("balance",(a+1,b-1,c)))
        for kind,to in targets:
            direction = tuple(compare(g,ab,j,gs[to],br[to][j],j,s)
                              for j,ab in enumerate(br[key]))
            cls = ("all right" if min(direction)==1 else
                   "unresolved" if 0 in direction else "has left shift")
            counts[kind,cls] += 1
            if cls != "all right":
                examples.setdefault((kind,cls),(key,to,direction))
        for label,first,last in (("minimum",low,key),("maximum",key,high)):
            if first != last and label not in extreme_failures:
                for j in range(m):
                    v = compare(gs[first],br[first][j],j,gs[last],br[last][j],j,s)
                    if v != 1:
                        extreme_failures[label] = (first,last,j+1,v)
                        break
    for j in range(m-1):
        # Certified lower bound on min t_(j+1) / max t_j across the slice.
        top = max(br[k][j][1] for k in gs)
        bot = min(br[k][j+1][0] for k in gs)
        assert bot > top
        if global_gap is None or bot*global_gap[1] < top*global_gap[0]:
            global_gap = bot,top,n,j+1
print("exact root-order comparisons:", sorted(counts.items()))
print("first exceptions or unresolved comparisons:",examples)
print("first exceptions to extremal shapes (all N=4..40):",extreme_failures)
u,v,n,j = global_gap
print("minimum certified adjacent-band ratio, lower bound",f"{u}/{v}",
      "at N",n,"between roots",j,"and",j+1,
      "uniform guarantee (strictly above this many hundredths)",100*u//v)
```
