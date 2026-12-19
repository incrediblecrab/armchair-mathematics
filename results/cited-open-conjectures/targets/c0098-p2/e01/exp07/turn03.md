```python
from itertools import combinations
from sympy import GF, primitive_root
from sympy.polys.rings import ring

def audit(p, h, B, C):
    g = int(primitive_root(p))
    m = (p-1)//h
    assert len(B) == len(C) == m
    cosets = [[pow(g, i+m*j, p) for j in range(h)] for i in range(m)]
    P = [(0,0,0)] + [(s, b*s % p, c*s*s % p)
                       for S,b,c in zip(cosets,B,C) for s in S]
    P.sort()
    inv = [0]+[pow(i,-1,p) for i in range(1,p)]
    def chord(a,b):
        q = inv[(a[0]-b[0]) % p]
        return ((a[1]-b[1])*q % p, (a[2]-b[2])*q % p)
    def det(a,b,c):
        return (a[0]*(b[1]*c[2]-b[2]*c[1])
                +a[1]*(b[2]*c[0]-b[0]*c[2])
                +a[2]*(b[0]*c[1]-b[1]*c[0])) % p
    minor = next((i,j,k,det(P[i],P[j],P[k]))
                 for i,j,k in combinations(range(1,p),3) if det(P[i],P[j],P[k]))
    dirs = {chord(a,b) for a,b in combinations(P,2)}
    rep = {chord(P[S[0]],P[r*S[0] % p]) for S in cosets for r in range(p) if r != 1}
    Z = {u for u,w in rep if w == 0}
    K = {(u,pow(w,h,p)) for u,w in rep if w}
    D = len(Z)+h*len(K)
    assert len(set(P)) == p and len(dirs) == D

    R,x,y,z = ring("x,y,z",GF(p))
    G = R.one
    for u in Z:
        G *= x+u*y
    for u,v in K:
        G *= (x+u*y)**h - (-1)**h*v*z**h
    direct = R.one
    for u,w in dirs:
        direct *= x+u*y+w*z
    assert G == direct

    L = [a*x+b*y+c*z for a,b,c in P]
    for r in range(1,p-1):
        F = sum((ell**r for ell in L),R.zero)
        if F:
            break
    assert F
    minors = [x**p*y-x*y**p, x**p*z-x*z**p, y**p*z-y*z**p]
    Q,rem = (F*G).div(minors)
    assert not rem and F*G == sum((a*b for a,b in zip(Q,minors)),R.zero)
    U = (Q[2],-Q[1],Q[0])
    e = r+D-p-1
    assert all(sum(mon) == e for poly in U for mon in poly)
    assert all(not (U[0]+u*U[1]+w*U[2]).div([x+u*y+w*z])[1] for u,w in dirs)
    print(f"p={p} h={h} |Z|={len(Z)} |K|={len(K)} D={D} "
          f"rank minor (t1,t2,t3,det)={minor} first nonzero moment r={r} "
          f"determinant coefficient degree e={e} e-r={e-r}; "
          f"orbit product, polynomial identity, all {D} divisibilities exact", flush=True)
    if p == 5:
        print("P=",P,"Z=",sorted(Z),"K=",sorted(K),flush=True)

audit(5,2,(0,1),(1,0))
B = (0,0,1,1,5,1)
audit(7,1,B,tuple((b*b-1)%7 for b in B))
audit(7,2,(0,0,1),(1,4,2))
audit(11,2,(0,0,1,5,9),(1,3,9,5,4))
audit(13,3,(0,1,0,1),(1,0,12,0))
```
