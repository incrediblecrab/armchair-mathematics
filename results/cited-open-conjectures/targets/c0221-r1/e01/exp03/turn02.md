```python
from functools import cache, reduce
from fractions import Fraction
from math import gcd, lcm

@cache
def basis(x, y, n=4):
    if n == 1:
        return (((x, y),),) if (x+y) % 2 == 0 else ()
    return tuple(((a,b),) + T
                 for a in range(x+1) for b in range(y+1) if (a+b) % 2 == 0
                 for T in basis(x-a,y-b,n-1))

def matrix(x,y):
    B = basis(x,y)
    index = {T:i for i,T in enumerate(B)}
    cols, forced = [], {}
    for k in (8,6,4,2):
        for a in range(max(0,k-y),min(x,k)+1):
            b = k-a
            for A in basis(x-a,y-b):
                rows = tuple(index[A[:j]+((u+a,v+b),)+A[j+1:]]
                             for j,(u,v) in enumerate(A))
                assert max(rows) == rows[0] and len(set(rows)) == 4
                forced.setdefault(rows[0],len(cols))
                cols.append((rows,tuple(u+v for u,v in A)))
    return len(B),cols,forced

def cancel(v,w,p):
    a,b = v[p],w[p]
    g = gcd(a,b)
    a,b = a//g,b//g
    v = {i:b*c for i,c in v.items()}
    for i,c in w.items():
        z = v.get(i,0)-a*c
        if z:
            v[i] = z
        else:
            v.pop(i,None)
    if v:
        g = abs(reduce(gcd,v.values()))
        if g > 1:
            v = {i:c//g for i,c in v.items()}
    return v

def rem(v,piv):
    while v and (p:=max(v)) in piv:
        v = cancel(v,piv[p],p)
    return v

def insert(v,piv):
    v = rem(v,piv)
    if v:
        piv[max(v)] = v

def kernel(n,cols,forced,t):
    eq = [dict(zip(rows,(1+t*s for s in weights))) for rows,weights in cols]
    piv = {p:eq[j] for p,j in forced.items()}
    used = set(forced.values())
    core = []
    for j,w in enumerate(eq):
        if j not in used:
            v = rem(w,piv)
            if v:
                core.append((len(v),j,v))
    for _,_,v in sorted(core,key=lambda item:item[:2]):
        insert(v,piv)
    ordered = sorted(piv.items())
    K = []
    for f in sorted(set(range(n))-piv.keys()):
        z = [0]*n
        z[f] = 1
        for p,w in ordered:
            val = -sum(c*z[i] for i,c in w.items() if z[i])
            if val:
                z[p] = Fraction(val,w[p])
        L = lcm(*(c.denominator for c in z))
        v = {i:int(c*L) for i,c in enumerate(z) if c}
        assert all(sum(c*v.get(i,0) for i,c in w.items()) == 0 for w in eq)
        K.append(v)
    return K

for x,y in [(4,4),(5,3),(5,5),(6,4),(6,6),(7,5)]:
    n,cols,forced = matrix(x,y)
    K0 = kernel(n,cols,forced,0)
    print("bidegree",(x,y),"classical kernel dimension",len(K0),flush=True)
    pos = {}
    for t in range(1,9):
        Kt = kernel(n,cols,forced,t)
        for v in Kt:
            insert(v,pos)
        both = pos.copy()
        for v in K0:
            insert(v,both)
        print("  t, dim K(t), rank sum K(1..t), rank including K(0):",
              t,len(Kt),len(pos),len(both),flush=True)
        if len(pos) == len(both):
            # For each v0 choose vi in K(i) with sum_{i=0}^t vi=0.
            # F(q)=sum_i vi*prod_{j!=i}(q-j) then has degree <=t-1.
            # M(q)^T F(q) has degree <=t and vanishes at all t+1 nodes.
            # F(0)=(-1)^t t! v0, so a whole classical basis lifts.
            print("  certified formal kernel dimension",len(K0),
                  "polynomial lift degree at most",t-1,flush=True)
            break
    else:
        print("  formal equality not certified",flush=True)
```
