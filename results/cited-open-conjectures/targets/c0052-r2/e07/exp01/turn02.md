```python
from math import comb
from functools import cache

@cache
def T(U,V,d,n,m):
    # [w^n y^m] (y+w)^U (1+w*y)^V / (1-w^2)^d
    if n < 0 or not 0 <= m <= U+V or (n-m+U) % 2:
        return 0
    z = (n-m+U)//2
    return sum(comb(U,j)*comb(V,m-U+j)*comb(z-j+d-1,d-1)
               for j in range(max(0,U-m),min(U,U+V-m,z)+1))

@cache
def prefix(p,a):
    h = []
    for q in range(2*a+1):
        v,rem = divmod(comb(p-a,a-1)*T(a,a,2*a,p-a,q),a)
        assert not rem
        h.append(v)
    return h

@cache
def gamma(p,r):
    s = (p+r)%2
    k = 4+s
    c = [0]*5
    for a in range(1,min(k,(p+1)//2)+1):
        l,h = k-a,p+1-2*a
        for j in range(5):
            m = 2*j+s
            z = 0
            for q,v in enumerate(prefix(p,a)):
                if not v:
                    continue
                U,V = q+l,2*a-q+l
                if not l:
                    z += v*T(U,V,2*k,r,m)
                else:
                    z += v*(h*T(U,V,2*k,r-l,m)
                            + q*T(U-1,V,2*k,r-l-1,m)
                            + (2*a-q)*T(U,V-1,2*k,r-l-1,m-1)
                            + 4*a*T(U,V,2*k+1,r-l-2,m))
            if l:
                z,rem = divmod(z*comb(p+r-k-a,l-1),l)
                assert not rem
            c[j] += z
    assert c == c[::-1]
    return c[0],c[1]-4*c[0],c[2]-2*c[1]+2*c[0]

def direct(p,r):
    # Preorder traversal: append a first child or the next sibling
    # of a vertex on the open path. Check labels on both relations.
    n = p+r
    row = [0]*5
    path = [(0,0)]
    vertices = [(0,0)]
    deg = [0]*(n+1)
    def visit(a,b):
        if not (a or b):
            ee = sum(not (deg[j]%2) and depth%2==0
                     for j,(_,depth) in enumerate(vertices))
            oe = sum(not (deg[j]%2) and depth%2==1
                     for j,(_,depth) in enumerate(vertices))
            if ee//2 == n//2-4:
                row[oe//2] += 1
            return
        old = path[:]
        for d in range(1,len(old)+1):
            parent = old[d-1][1]
            lower = old[d][0] if d < len(old) else old[d-1][0]
            for label,available in ((1,a),(2,b)):
                if available and label>=lower:
                    path[:] = old[:d]+[(label,len(vertices))]
                    vertices.append((label,d))
                    deg[parent] += 1
                    visit(a-(label==1),b-(label==2))
                    deg[parent] -= 1
                    vertices.pop()
        path[:] = old
    visit(p,r)
    return row

def diffs(v):
    v = list(v)
    while v:
        yield v[0]
        v = [b-a for a,b in zip(v,v[1:])]

for s in (0,1):
    for p in range(2,8+2*s,2):
        r = 8+s-p
        a,b,c = gamma(p,r)
        row = direct(p,r)
        assert row == [a,4*a+b,6*a+2*b+c,4*a+b,a]
        print("preorder boundary",p,r,row)

# Cover the entire admissible domain by quadrants based at the
# minimal-size profiles. Test whether all forward differences are
# nonnegative even at these smaller anchors, without separate strips.
for s in (0,1):
    k = 4+s
    b = 3*k-2
    C = 20 if s else 36
    for p0 in range(2,8+2*s,2):
        r0 = 8+s-p0
        stats = []
        for j in range(4):
            d = b if j<3 else 2*b
            def f(p,r):
                a,e,c = gamma(p,r)
                return (a,e,c,e*e-C*a*c)[j]
            rows = [list(diffs(f(p0+2*i,r0+2*h) for h in range(d+1)))
                    for i in range(d+1)]
            v = [z for col in zip(*rows) for z in diffs(col)]
            stats.append((v[0],sum(z<0 for z in v),sum(z>0 for z in v),
                          min(v)))
        print("anchor",p0,r0,"(constant,negative,positive,min) g0,g1,g2,margin",stats)
```
