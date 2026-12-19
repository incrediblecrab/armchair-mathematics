```python
from itertools import permutations
from functools import cache
from collections import Counter
from math import comb, prod, gcd
import numpy as np

def numer(L, d):
    return [sum((-1)**j * comb(d+1,j) * L[i-j] for j in range(i+1))
            for i in range(len(L))]

def gammas(h, s):
    g = []
    for i in range(s//2+1):
        g.append(h[i] - sum(comb(s-2*a,i-a)*v for a,v in enumerate(g)))
    return tuple(g)

@cache
def factors(q,k):
    masks = range(1,2**q-1)
    def rows(prefix,left):
        if len(prefix)==q:
            yield prefix
        else:
            for x in range(left+1):
                yield from rows(prefix+(x,),left-x)
    X = np.array(list(rows((),k)), dtype=np.int64)
    F = np.ones((2**q,len(X)), dtype=np.int64)
    for m in masks:
        b = q-m.bit_count()
        slack = k-X[:,[i for i in range(q) if m>>i&1]].sum(axis=1)
        F[m] = np.array([comb(i+b,b) for i in range(k+1)])[slack]
    return F

def counts(q,B,K):
    ans = []
    for k in range(K+1):
        F = factors(q,k)
        bound = F.shape[1]*prod(comb(k+q-m.bit_count(),q-m.bit_count()) for m in B)
        dtype = np.int64 if bound < 2**63 else object
        vals = np.ones(F.shape[1],dtype=dtype)
        for m in B:
            vals *= F[m]
        ans.append(int(sum(vals)) if dtype==object else int(vals.sum()))
    return ans

@cache
def neg_real(g):
    a = list(g)
    while a and not a[-1]:
        a.pop()
    deg = len(a)-1
    if deg == 0:
        return True
    b = [i*a[i] for i in range(1,len(a))]
    sturm = [a,b]
    while b:
        r = a[:]
        while r and len(r)>=len(b):
            shift = len(r)-len(b)
            lc, c = b[-1], r[-1]
            sign = 1 if lc>0 else -1
            r = [abs(lc)*v for v in r]
            for j,u in enumerate(b):
                r[j+shift] -= sign*c*u
            while r and not r[-1]:
                r.pop()
            if r:
                div = gcd(*r)
                r = [v//div for v in r]
        if not r:
            break
        a,b = b,[-v for v in r]
        sturm.append(b)
    def variations(values):
        signs = [v>0 for v in values if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    roots = variations([(-1)**(len(p)-1)*p[-1] for p in sturm])-variations([p[0] for p in sturm])
    return roots == deg-(len(sturm[-1])-1)

def screen(q,limit):
    masks = range(1,2**q-1)
    actions = [tuple(sum(1<<p[i] for i in range(q) if m>>i&1) for m in range(2**q))
               for p in permutations(range(q))]
    seen,polys = set(),set()
    by_s, zeros, nonreal = Counter(), Counter(), Counter()
    first_nonreal = None
    def multisets(start,room,B):
        yield B
        for m in range(start,2**q-1):
            b = q-m.bit_count()
            if b<=room:
                yield from multisets(m,room-b,B+(m,))
    for B in multisets(1,limit,()):
        if B in seen:
            continue
        seen.update(tuple(sorted(p[m] for m in B)) for p in actions)
        s = sum(q-m.bit_count() for m in B)
        L = counts(q,B,s//2)
        g = gammas(numer(L,q+s),s)
        if min(g)<0:
            print("NEGATIVE q,masks,s,L,g:",q,B,s,L,g,flush=True)
            return
        by_s[s]+=1
        polys.add((s,g))
        if g[-1]==0:
            zeros[s]+=1
        if not neg_real(g):
            nonreal[s]+=1
            if first_nonreal is None:
                first_nonreal=(B,s,g)
    print("q,degree limit:",q,limit,"orbits by s:",sorted(by_s.items()),
          "total:",sum(by_s.values()),"labeled:",len(seen),"distinct h*:",len(polys),
          "zero top:",sum(zeros.values()),"nonreal Gamma:",sum(nonreal.values()),
          "first nonreal:",first_nonreal,flush=True)

for q,lim in [(3,16),(4,12),(5,10)]:
    screen(q,lim)

q,B = 3,(1,3,5,5,6,6,6)
s = sum(q-m.bit_count() for m in B)
L = counts(q,B,s)
h = numer(L,q+s)
assert h==h[::-1]
print("unequal cyclic example q,masks,s,L,h,g:",q,B,s,L,h,gammas(h,s))
```
