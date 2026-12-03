```python
from itertools import combinations
from sympy import GF, primerange, primitive_root
from sympy.polys.rings import ring

def canon(w, p):
    w = tuple(x % p for x in w)
    s = pow(next(x for x in w if x), -1, p)
    return tuple(s*x % p for x in w)

def progression(p, k, d, a, b, c):
    v = (1, 0, 0)
    V = []
    for _ in range(k):
        V.append(v)
        for _ in range(d):
            x, y, z = v
            v = (a*z % p, (x+b*z) % p, (y+c*z) % p)
    return V

def check(p, name, V):
    k = len(V)
    h = (p-1)//k
    g = int(primitive_root(p))
    H = [pow(g, k*i, p) for i in range(h)]
    A = [(0,0,0)] + [tuple(t*x % p for x in v) for v in V for t in H]
    assert len(set(A)) == len(A) == p
    def det(u,v,w):
        a,b,c = u
        x,y,z = v
        i,j,l = w
        return (a*(y*l-z*j)+b*(z*i-x*l)+c*(x*j-y*i)) % p
    assert any(det(*tri) for tri in combinations(V,3))
    D = {canon(tuple(x-y for x,y in zip(u,v)),p) for u,v in combinations(A,2)}
    chords = {canon(v,p) for v in V}
    chords.update(canon(tuple(x-t*y for x,y in zip(u,v)),p)
                  for u,v in combinations(V,2) for t in H)
    assert chords == D
    if len(D) <= p:
        print("COUNTEREXAMPLE",p,sorted(A),sorted(D),flush=True)
        raise SystemExit

    # Turn the same distinct LCM roots into distinct dual linear factors.
    R,X,Y,Z = ring("X,Y,Z",GF(p))
    var = (X,Y,Z)
    def dot(v,W):
        return sum((x*y for x,y in zip(v,W)),R.zero)
    G = R.one
    for q in sorted(D):
        G *= dot(q,var)
    for r in range(h,p-1,h):
        F = h*sum((dot(v,var)**r for v in V),R.zero)
        if F:
            break
    else:
        raise AssertionError("no nonzero moment through p-2")
    # Other indices below r have zero moment by summing t^j over H.
    FG = F*G
    e = r+len(D)-p-1

    # Exact homogeneous division by X_i^p X_j - X_i X_j^p.
    # Record the quotients as U in FG = det(X^[p], X, U).
    coeffs = [{},{},{}]
    remainder = {}
    def add(dic,key,c):
        dic[key] = (dic.get(key,0)+c) % p
        if not dic[key]:
            del dic[key]
    for mon,coef in FG.items():
        m = list(mon)
        c = int(coef)
        while True:
            ij = next(((i,j) for i,j in ((0,1),(0,2),(1,2))
                       if m[i] >= p and m[j] > 0),None)
            if ij is None:
                break
            i,j = ij
            base = m[:]
            base[i] -= p
            base[j] -= 1
            add(coeffs[3-i-j],tuple(base), -c if (i,j)==(0,2) else c)
            m[i] -= p-1
            m[j] += p-1
        add(remainder,tuple(m),c)
    assert not remainder
    U = [R.from_dict(d) for d in coeffs]
    B = (Y**p*Z-Z**p*Y, Z**p*X-X**p*Z, X**p*Y-Y**p*X)
    assert dot(B,U) == FG and FG
    assert all(sum(m)==e for u in U for m in u)
    for q in D:
        L,T = dot(q,var),dot(q,U)
        if T:
            assert T.exquo(L)*L == T
    if name == "axes":
        assert FG == -h*dot(B,[x**(h+1) for x in var])
    print("p family k h |D| first_moment_r quotient_degree_e e-r:",
          p,name,k,h,len(D),r,e,e-r,flush=True)

axes = [(1,0,0),(0,1,0),(0,0,1)]
for p in map(int,primerange(5,62)):
    if (p-1)%3 == 0:
        check(p,"axes",axes)
for p,k in [(5,4),(7,6),(11,5),(13,6)]:
    check(p,"conic",[(1,t,t*t % p) for t in range(k)])
for p in (11,31):
    check(p,"bowtie",axes+[(1,1,0),(1,0,1)])
for p,k,d,abc in [(5,4,32,(2,1,0)),(11,5,29,(2,2,0)),
                  (13,6,204,(2,7,0))]:
    check(p,"extension",progression(p,k,d,*abc))
```
