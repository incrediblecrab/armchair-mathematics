```python
from itertools import combinations, accumulate
from math import factorial
from random import Random
from collections import Counter

def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for p in partitions(n-k, k):
            yield (k,) + p

def content(p):
    return sum(k*(k-1)//2 - i*k for i,k in enumerate(p))

P = list(partitions(36, 36))
def sums(p):
    return tuple(accumulate(p + (0,)*(36-len(p))))
Z = [sums(p) for p in P if content(p) == 0]
def nonsingular(p):
    s = sums(p)
    return not any(all(a >= b for a,b in zip(z,s)) for z in Z)

# Can a Young histogram isolate one factor of 5 in the additive
# C15 quotient, despite the order-dependent affine coordinate?
def val5(k):
    return k//5 + k//25
by_v5 = {}
for b in partitions(34, 34):
    v = sum(map(val5, b))
    by_v5.setdefault(v, []).append(b)
for v, blocks in sorted(by_v5.items()):
    good = [b for b in blocks if nonsingular(tuple(sorted(b+(2,), reverse=True)))]
    print("v5", v, "examined", len(blocks), "nonsingular", len(good), "examples", good[-4:])
    if good:
        break

# (a,b,c) acts by x -> ax+b on F7, with c in C15.
def mul(x,y):
    a,b,c=x
    A,B,C=y
    return (a*A%7,(b*A+B)%7,(c+C)%15)
def inv(x):
    a,b,c=x
    r=pow(a,-1,7)
    return (r,-b*r%7,-c%15)
I=(1,0,0)
J=(6,0,0)
pool=[(a,b,c) for a in range(1,7) for b in range(7) for c in range(15)
      if (a,b,c) not in (I,J)]
base=tuple(range(1,35))
swaps=[()] + list(combinations(range(34),2))
def swap(w,s):
    if not s:
        return w
    i,j=s
    a=list(w)
    a[i],a[j]=a[j],a[i]
    return tuple(a)
def digits(w):
    d=[0]*35
    for i,x in enumerate(w):
        d[x]=sum(y<x for y in w[i+1:])
    return tuple(d)
def neighborhood(w):
    return [digits(swap(w,s)) for s in swaps]
identity=neighborhood(base)
other=neighborhood(swap(base,(1,2)))
def state(A,d):
    x=I
    for i in range(2,35):
        if d[i]:
            x=mul(x,A[i,d[i]])
    return x
def build(seed):
    # Prescribe all identity-neighbor states without replacement.
    # For swap of labels i<j, d_j=j-i, d_h=1 for i<h<j.
    rng=Random(seed)
    targets=pool[:]
    rng.shuffle(targets)
    A={}
    for j in range(2,35):
        p=I
        for i in range(j-1,0,-1):
            t=J if j==2 else targets.pop()
            A[j,j-i]=mul(inv(p),t)
            if i>=2:
                p=mul(A[i,1],p)
    return A
def first_collision(A,nb):
    seen={}
    for k,d in enumerate(nb):
        g=state(A,d)
        if g in seen:
            return k,seen[g],g
        seen[g]=k
    return len(nb),None,None

# The involution J guarantees that relabeling 1<->2 left-multiplies
# every state by J. Test the next adjacent relabeling, 2<->3.
hist=Counter()
best=None
for seed in range(128):
    A=build(seed)
    assert first_collision(A,identity)[0]==562
    k,h,g=first_collision(A,other)
    hist[k]+=1
    if best is None or k>best[0]:
        best=(k,seed,h,g)
    if seed==0:
        print("seed 0, base=(2 3); zero-based position swaps, state:",
              swaps[h] if h is not None else None, swaps[k] if k<562 else None, g)
print("identity-perfect tables",sum(hist.values()),"survivors at (2 3)",hist[562])
print("distinct states before first repeat: min,max",min(hist),max(hist))
print("best (distinct prefix, seed, earlier index, repeated state)",best)
```
