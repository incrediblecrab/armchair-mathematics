```python
from itertools import combinations
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which

print("Presburger backends:", {s: (bool(find_spec(s)), find_library(s), which(s))
                               for s in ("islpy", "isl", "z3", "cvc5")})

pairs = list(combinations(range(3), 2))
def length(u):
    return sum(abs((u[j]-u[i])//3) for i,j in pairs)

def extrema(u):
    triples = [tuple(v-3*(i>p) for i,v in enumerate(u)) for p in range(3)]
    return tuple(h for t in triples for h in (max(t), -min(t)))

def ranges(u, L, U):
    for i,j in pairs:
        s = u[i]+u[j]
        lo,hi = max(L[i],s-U),min(U,s-L[j])
        yield i,j,range(lo+(u[j]-lo)%3,hi+1,3)

def neighbors(u,L,U):
    for i,j,r in ranges(u,L,U):
        for a in r:
            v = list(u)
            v[i],v[j] = a,u[i]+u[j]-a
            yield tuple(v)

def simple(u,i):
    a,b,c = u
    return ((c-3,b,a+3),(b,a,c),(a,c,b))[i]

def subwords(w):
    word = []
    v = w
    while v != (1,2,3):
        i = next(i for i in range(3) if length(simple(v,i)) < length(v))
        v = simple(v,i)
        word.append(i)
    I = {(1,2,3)}
    for i in reversed(word):
        I |= {simple(v,i) for v in I}
    return I

for m in (2,3,4,5,8,12,16):
    U=1+3*m
    L=(3-3*m,3-3*m,6-3*m)
    w=(U,L[1],2)
    I={(a,b,6-a-b) for a in range(L[0],U+1) for b in range(L[1],U+1)
       if L[2]<=6-a-b<=U and a%3!=b%3}
    assert I==subwords(w) and length(w)==4*m-1
    ell={u:length(u) for u in I}
    q={u:sum(len(r) for i,j,r in ranges(u,L,U))-ell[w] for u in I}
    H={u:extrema(u) for u in I}
    pos=[u for u in I if q[u]>0]
    profile=Counter()
    examples=[]
    for x in sorted(I):
        if x[0]<=x[1] or q[x]!=0: continue
        E=[y for y in neighbors(x,L,U) if y[0]>y[1] and ell[y]>ell[x] and q[y]>0]
        P=max((q[z] for z in pos if all(a<=b for a,b in zip(H[x],H[z]))),default=0)
        profile[P,len(E)] += 1
        if P and (m==3 or not E):
            examples.append((x,ell[x],P,[(y,q[y],ell[y]-ell[x]) for y in E]))
    print("m, |I|, #M, histogram (P,E) at zero-defect maxima:",m,len(I),len(I)//2,sorted(profile.items()))
    if examples: print("examples:",examples[:12])
```
