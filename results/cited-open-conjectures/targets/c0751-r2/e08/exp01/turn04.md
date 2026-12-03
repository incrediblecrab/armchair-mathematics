```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import sympy as sp

# Seek a smaller exclusion certificate for the 17 surviving incidence types:
# use only rational row reduction in degrees one and two, with no numerical
# solving. Also distinguish planar obstructions from those needing a midpoint.
rows = """
012 03/56 046 136 057 147 26/37 27/15 67/2345
012 03/56 046 13/05 16/07 36/57 147 26/37 27/15 67/2345
012 03/56 046 36/05 16/07 13/57 147 26/37 27/15 67/2345
012 03/56 046 13/57 16/07 36/147/05 26/37 27/15 67/2345
012 03/56 046 36/57 16/07 26/13 147 37/05 27/15 67/2345
012 03/56 046 36/57 16/07 1347/05 26/15 27/35 245 67/23
012 03/56 046 136/057 147 26/37 27/15 67/2345
012 03/56 13/046/57 16/07 147 36/05 26/37 27/15 67/2345
012 03/56 13/046/57 16/07 36/147/05 26/37 27/15 67/2345
01/23 245 035 15/26 046 36/27 16/07 56/1347 57/02 67/12
01/23 245 03/67 05/27 047 357 17/26 15/06 1346/02 56/12
01/23 03/56 13/0246 16/05 36/07 257 147 37/15 67/345/12
123 145 03/16 25/17 05/67 35/0247 37/06 57/26 346 56/01
123 145 25/16 03/17 05/67 35/0247 37/06 57/26 346 56/01
123 145 03/67 25/17 05/16 35/0247 37/06 57/26 346 56/01
123 145 25/67 03/17 05/16 35/0247 37/06 57/26 346 56/01
123 03/56 146 26/57 06/17 0247/15 36/05 37/25 67/345/01
""".strip().splitlines()

sites = (0,1,2,3,5,6,7)
v = sp.symbols("t0 t1 t2 t3 t5 t6 t7")
t = dict(zip(sites,v))
mon = tuple(x*y for x,y in combinations_with_replacement(v,2))

def coeffs(p, basis):
    p = sp.Poly(p,*v)
    return [p.coeff_monomial(b) for b in basis]

def model(row):
    events = [[tuple(map(int,b)) for b in ev.split("/")] for ev in row.split()]
    arms = sorted((tuple(i for i in b if i != 4) for ev in events for b in ev if 4 in b),
                  key=lambda b:(-len(b),b))
    assert tuple(map(len,arms)) == (3,2,2)
    xy = {4:(0,0)}
    nonzero = list(v)
    for arm,(a,b) in zip(arms,((1,0),(0,1),(1,1))):
        for i in arm:
            xy[i]=(a*t[i],b*t[i])
        nonzero.extend(t[i]-t[j] for i,j in combinations(arm,2))
    eq, mids = [], []
    for ev in events:
        seg=[(xy[j][0]-xy[i][0],xy[j][1]-xy[i][1])
             for block in ev for i,j in zip(block,block[1:])]
        a,b=seg[0]
        eq.extend(a*d-b*c for c,d in seg[1:])
        if len(ev)==1 and 4 in ev[0] and len(ev[0])==3:
            mids.append(sum(t[i] for i in ev[0] if i!=4))
    return eq,mids,nonzero

def mulmap(f):
    return sp.Matrix([coeffs(f*x,mon) for x in v]).T

def rowbasis(A):
    R,piv=A.rref()
    return R[:len(piv),:]

def proof(eq,linear,nonzero):
    Q=sp.Matrix([coeffs(p,mon) for p in eq])
    L=sp.Matrix([coeffs(p,v) for p in linear]) if linear else sp.zeros(0,7)
    L=rowbasis(L)
    maps=[mulmap(f) for f in nonzero]
    while True:
        for i,f in enumerate(nonzero):
            if L.col_join(sp.Matrix([coeffs(f,v)])).rank()==L.rows:
                return str(f)
        # Z annihilates exactly the known quadratic row space.
        W=Q
        for r in L.tolist():
            form=sum(a*x for a,x in zip(r,v))
            W=W.col_join(mulmap(form).T)
        basis=W.nullspace()
        Z=sp.Matrix.hstack(*basis).T if basis else sp.zeros(0,28)
        added=[]
        for M in maps:
            # If f*g is an established quadratic equation and f != 0,
            # g is a new linear equation.
            added.extend(g.T for g in (Z*M).nullspace())
        L2=rowbasis(L.col_join(sp.Matrix.vstack(*added))) if added else L
        if L2.rows==L.rows:
            return None
        L=L2

counts=Counter()
for i,row in enumerate(rows):
    eq,mids,nz=model(row)
    result=None
    for k in range(len(mids)+1):
        for subset in combinations(mids,k):
            f=proof(eq,subset,nz)
            if f is not None:
                result=(k,tuple(map(str,subset)),f)
                break
        if result is not None:
            break
    counts[result[0] if result is not None else "not excluded at degree 2"]+=1
    print(i,"(number of midpoint equations, equations, forced-zero nonzero form)",result,flush=True)
print("totals",dict(counts))
```
