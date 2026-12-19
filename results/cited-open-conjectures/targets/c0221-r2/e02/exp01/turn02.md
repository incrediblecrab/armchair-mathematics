```python
from collections import deque
from functools import cache
from itertools import product
from math import gcd, lcm

chars = ((1,1), (1,-1), (-1,1), (-1,-1))

@cache
def comps(d):
    return tuple((i,j,k,d-i-j-k) for i in range(d+1)
                 for j in range(d-i+1) for k in range(d-i-j+1))

@cache
def basis(a,b,e,f):
    out = []
    for x,y in product(comps(a), comps(b)):
        z = tuple(zip(x,y))
        if any((u+v)%2 != p for (u,v),p in zip(z,(0,0,1,1))):
            continue
        if z[0]>z[1] or z[2]>z[3]:
            continue
        if (e<0 and z[0]==z[1]) or (f<0 and z[2]==z[3]):
            continue
        out.append(z)
    return tuple(sorted(out))

def stack(a,b,e,f):
    src = basis(a,b,e,f)
    n = len(src)
    index = {z:i for i,z in enumerate(src)}
    for s in (2,4,6,8):
        for h in range(max(0,s-b),min(s,a)+1):
            k = s-h
            for z in basis(a-h,b-k,e,f):
                # One row of [A | B], for the lowering pencil A+qB.
                row = {}
                for j,(u,v) in enumerate(z):
                    w = list(z)
                    w[j] = (u+h,v+k)
                    sign = 1
                    for i,c in ((0,e),(2,f)):
                        if w[i]>w[i+1]:
                            sign *= c
                            w[i],w[i+1] = w[i+1],w[i]
                    t = index.get(tuple(w))
                    if t is not None:
                        row[t] = row.get(t,0)+sign
                        row[n+t] = row.get(n+t,0)+sign*(u+v)
                yield {j:t for j,t in row.items() if t}

def primitive(v):
    g = gcd(*v.values())
    return {j:t//g for j,t in v.items()} if g>1 else v

def cancel(v,w,i):
    c,d = v[i],w[i]
    g = gcd(c,d)
    c,d = c//g,d//g
    out = {j:d*t for j,t in v.items()}
    for j,t in w.items():
        t = out.get(j,0)-c*t
        if t:
            out[j] = t
        else:
            out.pop(j,None)
    return primitive(out)

def reduce_new(v,piv):
    while v:
        i = min(v)
        if i not in piv:
            return primitive(v)
        v = cancel(v,piv[i],i)
    return v

def dot(w,v):
    if len(w)>len(v):
        w,v = v,w
    return sum(t*v.get(j,0) for j,t in w.items())

def check(a,b,e,f):
    n = len(basis(a,b,e,f))
    piv = {}
    for v in stack(a,b,e,f):
        v = reduce_new(v,piv)
        if v:
            piv[min(v)] = v
    top = sorted(i for i in piv if i<n)
    r = len(top)
    if r==n:
        return (r,0,0)

    # Constant rational row operations give top equations with diagonal
    # pivot columns in A, and bottom equations q*L*u=0.
    for pos in reversed(range(r)):
        i = top[pos]
        for j in top[:pos]:
            if i in piv[j]:
                piv[j] = cancel(piv[j],piv[i],i)
    L = [{j-n:t for j,t in w.items()} for i,w in piv.items() if i>=n]
    delta = lcm(*(piv[i][i] for i in top))
    T = {}
    for i in top:
        k = -delta//piv[i][i]
        T[i] = {j-n:k*t for j,t in piv[i].items() if j>=n}

    # On a vector v with L*v=0, T(v)/delta solves A*u=-B*v,
    # with all free coordinates of u zero. Start from a basis of ker A.
    queue = deque()
    for j in range(n):
        if j not in piv:
            v = {j:delta}
            for i in top:
                if j in piv[i]:
                    v[i] = (-delta//piv[i][i])*piv[i][j]
            queue.append(primitive(v))

    # Check L on the entire T-invariant closure, not just on a finite
    # truncation of guessed length. If it vanishes, (I-q*T/delta)^(-1)
    # lifts every classical kernel vector over Q(q).
    span = {}
    while queue:
        v = reduce_new(queue.popleft(),span)
        if not v:
            continue
        if any(dot(w,v) for w in L):
            return (r,n-r,"OBSTRUCTION")
        span[min(v)] = v
        u = {i:x for i,w in T.items() if (x:=dot(w,v))}
        if u:
            queue.append(primitive(u))
    return (r,n-r,len(span))

print("character order ++,+-,-+,--; (classical rank, nullity, exact lift-closure dimension)",flush=True)
for degree in (8,10,12):
    for b in range(degree//2,0,-1):
        a = degree-b
        print((a,b),[check(a,b,e,f) for e,f in chars],flush=True)
```
