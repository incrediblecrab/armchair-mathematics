```python
from itertools import product, permutations, combinations
from collections import Counter
from math import gcd
from fractions import Fraction
import numpy as np

def grid(n):
    return np.array([y for y in product(range(-n,n+1), repeat=3)
                     if (y[0]-y[1])%2 == (y[1]-y[2])%2 == 0], dtype=np.int64)

def canon(y):
    return max(tuple(sorted(y,reverse=True)),tuple(sorted((-z for z in y),reverse=True)))

def orbit(y):
    return {tuple(b*z for z in p) for b in (1,-1) for p in permutations(y)}

R = set(product((-1,1), repeat=3))
Y = grid(3)
reps = sorted({canon(tuple(map(int,y))) for y in Y if max(abs(y))>1})
O = list(map(orbit,reps))
seed = reps.index(canon((2,-2,0)))
main = {ids for k in (0,1,2) for ids in combinations(range(len(O)),k)}
extra = {tuple(sorted((*ids,seed))) for ids in combinations([i for i in range(len(O)) if i!=seed],2)}

def facets3(V):
    i,j,k = np.array(list(combinations(range(len(V)),3))).T
    n = np.cross(V[j]-V[i],V[k]-V[i])
    z = n@V.T - (n*V[i]).sum(axis=1)[:,None]
    nz = np.any(n!=0,axis=1)
    n = np.vstack((n[nz & (z.max(axis=1)<=0)],-n[nz & (z.min(axis=1)>=0)]))
    n = np.unique(n//np.gcd.reduce(abs(n),axis=1)[:,None],axis=0)
    return tuple(map(tuple,np.column_stack((n,(n@V.T).max(axis=1)))))

hulls = {}
for ids in sorted(main|extra,key=lambda a:(len(a),a)):
    V = np.array(sorted(R.union(*(O[i] for i in ids))),dtype=np.int64)
    fac = facets3(V)
    if fac not in hulls: hulls[fac] = [ids,V,False,False]
    if ids in main: hulls[fac][2]=True
    if seed in ids: hulls[fac][3]=True

def indices(mask):
    while mask:
        u = mask & -mask
        yield u.bit_length()-1
        mask ^= u

def facets4(V,fac):
    J = np.array([(e,*r) for e in (-1,1) for r in sorted(R)] +
                 [(0,*v) for v in V],dtype=np.int64)
    i,j = np.array(list(combinations(range(len(V)),2))).T
    I = np.eye(3,dtype=np.int64)
    n = np.vstack([np.array(fac)[:,:3],I,-I] +
                  [s*np.cross(V[j]-V[i],a) for s in (-1,1) for a in I])
    n = n[np.any(n!=0,axis=1)]
    n = np.unique(n//np.gcd.reduce(abs(n),axis=1)[:,None],axis=0)
    h = (n@V.T).max(axis=1)
    gap = h-abs(n).sum(axis=1)
    assert min(gap)>=0
    # Facet normals of a slice (1-|t|)S+|t|R come from facets
    # of S or R, or from nonparallel edges of the two summands.
    A = np.vstack([np.column_stack((s*gap,n,h)) for s in (-1,1)] +
                  [np.array([[-1,0,0,0,1],[1,0,0,0,1]])])
    z = A[:,4,None]-A[:,:4]@J.T
    assert z.min()>=0
    lookup = {}
    for a,row in zip(A,z):
        mask = sum(1<<int(i) for i in np.flatnonzero(row==0))
        if mask: lookup[mask] = a
    masks = []
    for m in sorted(lookup,key=lambda m:(-m.bit_count(),m)):
        if not any((m&f)==m for f in masks): masks.append(m)
    return J,masks,np.array([lookup[f] for f in masks])

group = list(product((1,-1),(1,-1),permutations(range(3))))
fixY = np.array([np.all(Y==b*Y[:,p],axis=1) for e,b,p in group])

def all_face_orbits(J,facets,A):
    jdict = {tuple(j):i for i,j in enumerate(J)}
    maps = [[1<<jdict[(e*x,*(b*y[i] for i in p))] for x,*y in J] for e,b,p in group]
    full = (1<<len(J))-1
    faces = {full:4,**{f:3 for f in facets}}
    for f,g in combinations(facets,2):
        m = f&g
        if m in faces or m.bit_count()<3: continue
        x = J[list(indices(m))]
        v = x[1]-x[0]
        k = np.flatnonzero(v)[0]
        if np.any((x-x[0])*v[k] != (x[:,k]-x[0,k])[:,None]*v):
            faces[m]=2
    a = A[:,0]
    slack = A[:,4,None]-A[:,1:4]@Y.T
    inside = np.all(slack>=0,axis=0)
    seen = set()
    rows = []
    for m,dim in sorted(faces.items(),key=lambda z:(-z[1],z[0])):
        if m in seen: continue
        inds = tuple(indices(m))
        images = [sum(mp[i] for i in inds) for mp in maps]
        seen.update(images)
        stab = [s for s,n in enumerate(images) if n==m]
        active = np.array([i for i,f in enumerate(facets) if (f&m)==m],dtype=np.int64)
        ok = inside & fixY[stab].all(axis=0)
        forces_zero = any(group[s][0]<0 for s in stab)
        nonvert = [i for i in active if a[i]!=0]
        if forces_zero or not nonvert:
            # With only vertical active facets and no axial constraint,
            # t=0 works whenever any t=x/H works over this y.
            p = np.zeros(len(Y),dtype=np.int64)
            d = 1
        else:
            i = nonvert[0]
            p = int(np.sign(a[i]))*slack[i]
            d = abs(int(a[i]))
        z = d*slack-a[:,None]*p
        ok &= np.all(z>=0,axis=0) & np.all(z[active]==0,axis=0)
        den = sorted({d//gcd(d,int(p[i])) for i in np.flatnonzero(ok)})
        den = tuple(q for q in den if not any(r<q and q%r==0 for r in den))
        # Face passes iff H is a multiple of at least one entry of den.
        normal = A[active,:4].sum(axis=0)
        normal //= max(1,int(np.gcd.reduce(abs(normal))))
        rows.append((dim,len(stab),tuple(map(int,normal)),den))
    assert seen==set(faces)
    assert sum(24//s for d,s,u,den in rows)==len(faces)
    return rows

perms3 = [(0,1,2),(1,0,2),(1,2,0)]
classes = list(product((1,-1),(1,-1),range(3)))
weights = np.array([(1,3,2)[k]*(1,-1,1)[k] for e,b,k in classes])
axial = np.array([e for e,b,k in classes])
D = []
for e,b,k in classes:
    v = np.convolve([1,-1],[1,-e])
    for ell in ((1,1,1),(1,2),(3,))[k]:
        v = np.convolve(v,[1]+[0]*(ell-1)+[-b**ell])
    D.append(v)
D = np.array(D).T

def degree2_certificate(A):
    B = np.zeros(2,dtype=np.int64)
    C = np.zeros_like(B)
    F = [Counter(),Counter()]
    N = []
    for m in range(3):
        ys = grid(3*m)
        slack = m*A[:,4,None]-A[:,1:4]@ys.T
        ok = np.all(slack>=0,axis=0)
        ys,slack = ys[ok],slack[:,ok]
        n,d = np.full(len(ys),m,dtype=np.int64),np.ones(len(ys),dtype=np.int64)
        for t,z in zip(A[:,0],slack):
            if t<=0: continue
            upd = z*d<n*t
            n[upd],d[upd]=z[upd],t
        g = np.gcd(n,d)
        n,d=n//g,d//g
        fix = np.array([np.all(ys==b*ys[:,perms3[k]],axis=1) for e,b,k in classes],dtype=np.int64)
        N.append(fix.sum(axis=1) + (axial==1)*(fix@(2*(n//d))))
        for j,w in enumerate((weights,weights*axial)):
            z = w*D[2-m]
            B[j] += z@fix.sum(axis=1)
            u = (2*z*(axial==1))@fix
            C[j] += u@(n//d)
            for x,y,v in zip(n%d,d,u):
                if x and v: F[j][Fraction(int(x),int(y))] += int(v)
    tr = sum(D[2-m]*N[m] for m in range(3))
    return ([v.tolist() for v in N[1:]],tr.tolist(),
            [(int(B[j]),int(C[j]),[(str(r),v) for r,v in sorted(F[j].items()) if v])
             for j in range(2)])

stats = [Counter() for _ in range(3)]
patterns = Counter()
for fac,(ids,V,primary,seeded) in hulls.items():
    J,masks,A = facets4(V,fac)
    rows = all_face_orbits(J,masks,A)
    missing = [row for row in rows if 1 not in row[-1]]
    pat = tuple(sorted(set(row[-1] for row in missing)))
    patterns[pat] += 1
    for i,yes in enumerate((primary,seeded,True)):
        if yes:
            stats[i]['hulls'] += 1
            stats[i]['valid_all_H'] += int(not missing)
            stats[i]['invalid_all_H'] += int(any(not row[-1] for row in missing))
            stats[i]['face_orbits'] += len(rows)
    if ids in ((),(0,),(4,),(12,)):
        print("special",ids,"face orbit counts (dim,stabilizer order,witness denominators):",
              sorted(Counter((d,s,den) for d,s,u,den in rows).items()))
        print("failed at H=1 (dim,stabilizer order,exposing normal,denominators):",missing)
        N,tr,form=degree2_certificate(A)
        print("H=1 N1,N2",N,"phi2",tr)
        print("24 * [mult_tau,mult_lambda] each as constant, H coeff, (r, floor(r*H) coeff):",form,flush=True)
for label,st in zip(("primary","seeded","union"),stats): print(label,dict(st))
print("patterns of failing-face divisibilities",patterns)
```
