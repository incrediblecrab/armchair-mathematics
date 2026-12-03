```python
from math import comb
from time import monotonic
from fractions import Fraction
import numpy as np
from sympy import primerange

n, m = 8241, 8238
e, c = 96, 4073
copies = {1373*j+s for j in range(7) for s in range(4)}
known = set(range(e)) | set(range(n-e+1,n+1)) | set(range(c,n-c+1)) | copies
states = [0]  # unique paired assignment from turn 1; F(0)=0
start = monotonic()

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

unit = sum(1 << (16*j) for j in range(4))
guard = unit << 15

def extend(p, q):
    global known, states, e, c
    r = m-q*p
    coef = [1]
    z = 1
    for i in range(1,r+1):
        z = z*(r-i+1)//i
        coef.append(((-1 if i&1 else 1)*z) % p)
    a = {}
    for j in range(q+1):
        f = (-1)**j*comb(q,j)
        for i in range(r+4):
            k = j*p+i
            assert k not in a
            a[k] = tuple((f*coef[i-s])%p if 0 <= i-s <= r else 0
                         for s in range(4))
    free = sorted(a.keys()-known)
    left, right = free[:len(free)//2], free[len(free)//2:]
    assert max(len(left),len(right)) <= 24
    def pack(v):
        return sum((int(x)%p) << (16*j) for j,x in enumerate(v))
    H, K, P = np.uint64(guard), np.uint64(unit*(32768-p)), np.uint64(p)
    def add(u,v):
        w = u+v
        return w - (((w+K)&H) >> np.uint64(15))*P
    def subs(cols):
        t = np.empty(1 << len(cols), dtype=np.uint64)
        t[0] = 0
        for j,w in enumerate(cols):
            k = 1 << j
            t[k:2*k] = add(t[:k],np.uint64(w))
        return t
    def chunks(cols):
        cut = min(17,len(cols))
        low = subs(cols[:cut])
        for h, off in enumerate(subs(cols[cut:])):
            yield h << cut, add(low,off)
    A = [pack(a[k]) for k in left]
    B = [pack([-v for v in a[k]]) for k in right]
    sortedA = subs(A)
    sortedA.sort()
    groups = {}
    for x in states:
        v = [0]*4
        for k in bits(x):
            if k in a:
                for s in range(4):
                    v[s] -= a[k][s]
        groups.setdefault(pack(v),[]).append(x)
    wanted = {}
    for off,b in chunks(B):
        for base, xs in groups.items():
            t = add(b,np.uint64(base))
            u = np.searchsorted(sortedA,t)
            idx = np.flatnonzero((u<len(sortedA)) & (sortedA[np.minimum(u,len(sortedA)-1)]==t))
            for i in idx:
                y = sum(1 << right[j] for j in bits(off+int(i)))
                wanted.setdefault(int(t[i]),[]).append((xs,y))
    del sortedA
    newstates = []
    needles = np.array(sorted(wanted), dtype=np.uint64)
    assert len(needles)
    for off,b in chunks(A):
        if len(needles)==1:
            found = np.flatnonzero(b==needles[0])
        else:
            u = np.searchsorted(needles,b)
            found = np.flatnonzero((u<len(needles)) & (needles[np.minimum(u,len(needles)-1)]==b))
        for i in found:
            y = sum(1 << left[j] for j in bits(off+int(i)))
            for xs,z in wanted[int(b[i])]:
                newstates.extend(x|y|z for x in xs)
    assert 0 in newstates
    known.update(a)
    e = max(e,n-q*p+1)
    if q==2: c = min(c,p)
    states = newstates
    print("q,p",q,p,"free",len(free),"e,c",e,c,"survivors",len(states),
          "elapsed",round(monotonic()-start,1),flush=True)

outer = list(reversed(list(map(int,primerange(6000,8147)))))
center = list(reversed(list(map(int,primerange(3050,4073)))))
extend(outer.pop(0),1)  # 8123: join 2^23 words per end
while outer and center:
    T = c-1
    Q = Fraction(T,n-T+1)
    U = n-2*T
    tail = Q/(1-Q*Q) + Fraction(2,U)*Q*(1+Q*Q)/(1-Q*Q)**2
    if states==[0] and tail < 1:
        print("linear dominance",T,U,tail)
        break
    choices = []
    for q,ls in ((1,outer),(2,center)):
        p = ls[0]
        d = max(0,n-q*p+1-e) + (max(0,c-p) if q==2 else 0)
        choices.append((d,q,p,ls))
    d,q,p,ls = min(choices,key=lambda a:a[:2])
    if d>24 or monotonic()-start>190 or (d>=18 and len(states)>12):
        print("pause: next alternatives", [a[:3] for a in choices],flush=True)
        break
    ls.pop(0)
    extend(p,q)
print("checkpoint: e,c",e,c,"count",len(states),"known beyond three blocks = six-step copies")
for x in states[:16]:
    print("ones",list(bits(x)))
```
