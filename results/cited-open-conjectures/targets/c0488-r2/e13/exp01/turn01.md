```python
from math import comb
from functools import lru_cache
from collections import Counter
from itertools import product

def ci(*degrees):
    h = [1]
    for d in degrees:
        h = [sum(h[max(0,i-d+1):i+1]) for i in range(len(h)+d-1)]
    return tuple(h)

@lru_cache(None)
def growth(i,n):
    if not n:
        return 0
    if i == 0:
        return 4
    left, result = n, 0
    for j in range(i,0,-1):
        if not left:
            break
        k = j
        while comb(k+1,j) <= left:
            k += 1
        left -= comb(k,j)
        result += comb(k+1,j+1)
    return result - int(i >= 3)

# Largest successor allowed by growth on q and on C-reverse(q).
def bounds(C):
    s = len(C)-1
    return tuple(tuple(max(y for y in range(C[i+1]+1)
                           if y <= growth(i,x)
                           and C[i]-x <= growth(s-i-1,C[i+1]-y))
                       for x in range(C[i]+1)) for i in range(s))

E, C = ci(3,4,4,4), ci(2,3,4,4)
U, V = bounds(E), bounds(C)
omega = sorted((p for p in product(range(5),repeat=5)
                if sum(p)==4 and 4 not in p[1:4]), reverse=True)
w = omega[16]
print("tuple, Hprime, full CI, factor CI:",w,sum(w[i]*4**(3-i) for i in range(4)),E,C)

def full(h):
    i = len(h)-1
    if sum(h)>101:
        return
    if i==11:
        if sum(h)==101 and E[4]-h[4]>=12:
            yield h
        return
    hi = min(U[i][h[-1]],16 if i==3 else E[i+1],101-sum(h))
    for x in range(hi+1):
        yield from full(h+(x,))

def fcap(i):
    return C[i] if 0<=i<=9 else 0

def step(i,x):
    if i==-1:
        return 1
    return V[i][x] if 0<=i<9 else 0

# At degree i the state x is a_i and h_i-x is b_{i-2}.
@lru_cache(None)
def edges(i,v,w):
    out=[]
    for x in range(fcap(i)+1):
        y=v-x
        if not 0<=y<=fcap(i-2):
            out.append(0)
            continue
        lo=max(0,w-step(i-2,y))
        hi=min(w,step(i,x))
        out.append(((1<<(hi-lo+1))-1)<<lo if lo<=hi else 0)
    return tuple(out)

def biggest_trace(h):
    # Backward viable sets, then take the greatest feasible path.
    good=[0]*12
    good[11]=1
    for i in range(10,-1,-1):
        e=edges(i,h[i],h[i+1])
        good[i]=sum(1<<j for j,t in enumerate(e) if t & good[i+1])
        if not good[i]:
            return
    if not good[0]&2:
        return
    x=1
    a=[x]
    for i in range(11):
        x=(edges(i,h[i],h[i+1])[x] & good[i+1]).bit_length()-1
        a.append(x)
    return tuple(a[:10]),tuple(h[i+2]-a[i+2] for i in range(10))

# For fixed h, feasible (a,b) are closed under componentwise
# (max(a,a'),min(b,b')): both growth bounds are monotone.
# Thus the greatest a and least b occur together. Two orders need
# b1<=a2 and b2<=a1; they exist iff this extremal pair has b<=a.
counts=Counter()
dist=Counter()
examples=[]
for h in full((1,4,10,19)):
    counts["full"]+=1
    ab=biggest_trace(h)
    if ab is None:
        continue
    counts["one order"]+=1
    a,b=ab
    if not all(x<=y for x,y in zip(b,a)):
        continue
    counts["both orders"]+=1
    dist[h[4]]+=1
    if len(examples)<8:
        k=tuple(E[i]-h[11-i] for i in range(12))
        examples.append((h,k,a,b))
print("distinct full profiles by stage:",dict(counts))
print("both orders by h_J(4):",sorted(dist.items()))
for row in examples:
    print("J, K, extremal trace, extremal colon:",*row)
```
