```python
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import gcd
import numpy as np
from sympy import factorint

# Mitchell's prime-field PSL3 list simplifies if neither 5 nor 7 divides
# |G|: no exceptional A6 or PSL2(7), and no subfield or unitary subgroup.
# Include p=7: the irreducible 3-dimensional defining-characteristic
# PSL2(7) module is Sym^2, so that subgroup lies in the conic stabilizer.
def audit(p):
    z = gcd(3,p-1)
    T = p*p+p+1
    N = p**3*(p**3-1)*(p*p-1)//z
    assert (p==7 or N%7) and N%5 and p>=7
    I = np.eye(3,dtype=np.int64)
    Z = [i for i in range(1,p) if pow(i,3,p)==1]
    units = range(1,p)
    def det(A):
        a,b,c,d,e,f,g,h,i = map(int,A.ravel())
        return (a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g))%p
    def inv(x):
        return pow(int(x),-1,p)
    def matpow(A,e):
        B = I
        while e:
            if e&1:
                B = B@A%p
            A = A@A%p
            e //= 2
        return B
    def companion(t,s):
        return np.array([[0,0,1],[1,0,-s],[0,1,t]],dtype=np.int64)%p
    def chars(A):
        a,b,c,d,e,f,g,h,i = map(int,A.ravel())
        return (a+e+i)%p,(a*e+a*i+e*i-b*d-c*g-f*h)%p
    repeated = {}
    for a in units:
        b = inv(a*a%p)
        repeated[(2*a+b)%p,(a*a+2*a*b)%p] = a
    def key(A):
        t,s = chars(A)
        a = repeated.get((t,s))
        if a is None:
            return t,s,0,0
        B = (A-a*I)%p
        if not np.any(B):
            return t,s,0,0
        if a*a*a%p==1:
            C = B@B%p
            if np.any(C):
                j = next(j for j in range(3) if np.any(C[:,j]))
                v = det(np.column_stack((I[:,j],B[:,j],C[:,j])))
                assert v
                return t,s,2,pow(v,(p-1)//z,p)
            return t,s,1,0
        # The eigenspace at the repeated eigenvalue is a plane iff rank=1.
        rank1 = not np.any(np.cross(B[[0,0,1]],B[[1,2,2]])%p)
        return t,s,0 if rank1 else 1,0

    # Enumerate ordinary SL classes first. The centralizer is in SL,
    # before projectivizing. Only a single Jordan block of length 3
    # splits a GL class into multiple SL classes.
    classes = {}
    def put(A,c):
        assert det(A)==1
        k = key(A)
        assert k not in classes and N*z%c==0
        classes[k] = (A,c)
    tags = {}
    for k in units:
        tags.setdefault(pow(k,(p-1)//z,p),k)
    for a,b,c in combinations_with_replacement(units,3):
        if a*b*c%p!=1:
            continue
        A = np.diag([a,b,c])
        r = len({a,b,c})
        put(A,{1:N*z,2:p*(p-1)*(p*p-1),3:(p-1)**2}[r])
        if r<3:
            j = 0 if a==b else 1
            A = A.copy()
            A[j,j+1] = 1
            put(A,p**3*(p-1) if r==1 else p*(p-1))
        if r==1:
            for k in tags.values():
                A = np.diag([a,a,a])
                A[0,1],A[1,2] = k,1
                put(A,z*p*p)
    squares = {i*i%p for i in range(p)}
    for t in range(p):
        for b in units:
            if (t*t-4*b)%p not in squares:
                put(np.array([[0,-b,0],[1,t,0],[0,0,inv(b)]])%p,p*p-1)
    singer = None
    for t in range(p):
        for s in range(p):
            if all((a**3-t*a*a+s*a-1)%p for a in units):
                A = companion(t,s)
                put(A,T)
                if singer is None and all(not np.array_equal(matpow(A,T//l),I)
                                          for l in factorint(T)):
                    singer = A.copy()
    assert singer is not None and sum(N*z//v[1] for v in classes.values())==N*z

    owner, cols = {},[]
    for k,(A,central) in classes.items():
        if k in owner:
            continue
        powers = [I]
        B = A
        while not any(np.array_equal(B,v*I) for v in Z):
            powers.append(B)
            B = B@A%p
        d = len(powers)
        ks = [j for j in range(d) if gcd(j,d)==1]
        images = Counter(key(v*powers[j]%p) for j in ks for v in Z)
        normal,r = divmod(central*images[k],z)
        assert not r and N%normal==normal%d==0
        diag = normal//d
        w,r = divmod(N*len(ks),d*diag)
        assert not r and w*z==sum(N*z//classes[j][1] for j in images)
        c = len(cols)
        assert all(j not in owner for j in images)
        owner.update((j,c) for j in images)
        cols.append((A,d,diag,w))
    assert owner.keys()==classes.keys() and sum(t[3] for t in cols)==N
    rows = []
    def local(H,hist,h,copies):
        assert h==sum(hist.values()) and N%h==0
        marks = []
        for c,(_,d,diag,w) in enumerate(cols):
            m,r = divmod((N//h)*hist[c],w)
            assert not r
            marks.append(m)
        rows.append((H,copies,N//h,marks))
    def divide(hist,a):
        assert all(v%a==0 for v in hist.values())
        return Counter({k:v//a for k,v in hist.items()})
    pts = np.array([(1,a,b) for a in range(p) for b in range(p)]+
                   [(0,1,b) for b in range(p)]+[(0,0,1)])
    point = [int(np.all(np.cross(pts,pts@A.T%p)%p==0,axis=1).sum())
             for A,_,_,_ in cols]
    rows.append(("point and dual line",2,T,point))

    hist = Counter()
    for seq in permutations(range(3)):
        R = I[:,seq]
        for a in units:
            for b in units:
                C = R*np.array([a,b,inv(det(R)*a*b%p)])
                hist[owner[key(C%p)]]+=1
    local("triangle",divide(hist,z),6*(p-1)**2//z,1)

    # Reconstruct the Frobenius on the algebra F_p[singer]. The basis
    # for the companion matrix is 1,alpha,alpha^2.
    e0 = I[:,0]
    F = np.column_stack([matpow(singer,p*j)@e0%p for j in range(3)])
    assert det(F)==1 and np.array_equal(matpow(F,3),I)
    hist = Counter()
    B = I
    for _ in range(T):
        for f in (I,F,F@F%p):
            hist[owner[key(B@f%p)]]+=1
        B = B@singer%p
    assert np.array_equal(B,I)
    local("Singer normalizer",divide(hist,z),3*T//z,1)

    def sym2(a,b,c,d):
        return np.array([[a*a,2*a*b,b*b],[a*c,a*d+b*c,b*d],[c*c,2*c*d,d*d]])*inv((a*d-b*c)%p)%p
    hist = Counter({owner[key(I)]:p-1})
    for t in range(p):
        for b in units:
            discr = (t*t-4*b)%p
            count = p*p-1 if not discr else p*(p+1 if discr in squares else p-1)
            hist[owner[key(sym2(0,-b,1,t))]]+=count
    local("conic PGL2(p)",divide(hist,p-1),p*(p*p-1),z)

    if z==3:
        # Normalizer in PGL of the Heisenberg 3^2; intersect it with PSL.
        # Each copy is counted up to inner conjugacy (the full PGL
        # normalizer has order 216 and normalizes its PSL intersection).
        w = next(v for v in Z if v!=1)
        F3 = np.array([[pow(w,i*j,p) for j in range(3)] for i in range(3)])
        gs = [np.diag([1,w,w*w%p]),I[:,[1,2,0]],F3,np.diag([1,1,w])]
        def project(A):
            return A*inv(next(x for x in A.ravel() if x))%p
        seen = {I.tobytes()}
        elems = [I]
        for A in elems:
            for g in gs:
                B = project(A@g%p)
                if B.tobytes() not in seen:
                    seen.add(B.tobytes())
                    elems.append(B)
        assert len(elems)==216
        cubes = {pow(a,3,p):a for a in units}
        hist = Counter()
        for A in elems:
            b = cubes.get(inv(det(A)))
            if b is not None:
                hist[owner[key(b*A%p)]]+=1
        h = sum(hist.values())
        assert h in (72,216)
        local("Hessian",hist,h,z*h//216)

    results = []
    for H,copies,ix,m in rows:
        assert sum(a*t[-1] for a,t in zip(m,cols))==N and m[0]==ix
        omitted = tuple((j,d,diag,w) for j,((_,d,diag,w),fix) in enumerate(zip(cols,m)) if not fix)
        D = sum(t[-1] for t in omitted)
        results.append((Fraction(D,N),H,copies,ix,D))
        if 325*D<=89*N:
            print("NONPOSITIVE",p,H,ix,D,N,"omitted",omitted,flush=True)
    print("PSL3",p,"|G| and unrestricted generator sum",N,
          "cyclic columns",len(cols),"maximal classes",sum(r[2] for r in results))
    for delta,H,copies,ix,D in sorted(results):
        print(" ",H,"copies",copies,"index",ix,"D",D,"delta",delta)
    print(" minimum gap",min(r[0] for r in results)-Fraction(89,325),flush=True)

for p in (7,17,47,73):
    audit(p)
```
