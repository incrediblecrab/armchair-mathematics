```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod
import numpy as np
from sympy import Matrix

# F4(2), E6(2), and twisted E6(2): compute actual parabolic fusion
# support, independently of any stored fusion. Work in the simply
# connected cover; its center is in every parabolic, so delta is unchanged.
#
# A semisimple s meets P iff it meets its Levi L. In that case every
# element with semisimple part s meets P: C(s) is connected and its
# intersection with P is a rational parabolic containing a Sylow 2-subgroup.
# Thus the H-class witnesses can here be taken in the semisimple Levi table.
target = Fraction(89,325)
q = 2

def weyl(A, nodes, tau):
    r = len(A)
    eye = np.eye(r,dtype=np.int16)
    refl = [eye.copy() for i in range(r)]
    for i in range(r):
        refl[i][i] -= A[i]
    group, ids = [eye], {eye.tobytes():0}
    for x in group:
        for i in nodes:
            y = x @ refl[i]
            k = y.tobytes()
            if k not in ids:
                ids[k] = len(group)
                group.append(y)
    M = np.stack(group)
    conjugate = []
    for i in nodes:
        Y = refl[i] @ M @ refl[tau[i]]
        conjugate.append([ids[y.tobytes()] for y in Y])
    used = bytearray(len(M))
    types = []
    for j in range(len(M)):
        if used[j]:
            continue
        used[j] = 1
        orbit = [j]
        for k in orbit:
            for a in conjugate:
                h = a[k]
                if not used[h]:
                    used[h] = 1
                    orbit.append(h)
        types.append((M[j][:,tau],len(orbit)))
    assert sum(k for w,k in types)==len(M)
    return M,types

def torus(w):
    # Kernel of qw-I on the rational coroot space modulo its lattice.
    # Columns of the inverse generate the full kernel, not just cyclic factors.
    r = len(w)
    a = Matrix((q*w-np.eye(r,dtype=np.int16)).tolist())
    d = abs(int(a.det()))
    mat = a.inv()*d
    assert all(v.is_Integer for v in mat)
    cols = [tuple(int(v)%d for v in mat.col(i)) for i in range(r)]
    zero = (0,)*r
    group,seen = [zero],{zero}
    for x in group:
        for v in cols:
            y = tuple((a+b)%d for a,b in zip(x,v))
            if y not in seen:
                group.append(y)
                seen.add(y)
    assert len(group)==d
    out = []
    for v in group:
        b = gcd(d,*v)
        out.append((d//b,tuple(a//b for a in v)))
    return out

def classify(M,points):
    # Only store orbit labels for queried torus elements. Packed keys use
    # exact integers; the least key over the Weyl orbit is its canonical label.
    by_order = defaultdict(set)
    for m,v in points:
        by_order[m].add(v)
    r = M.shape[1]
    result = {}
    M = M.astype(np.int32)
    for m,vs in by_order.items():
        assert m**r < 2**63
        weights = np.array([m**i for i in range(r)],dtype=np.int64)
        vecs = np.array(sorted(vs),dtype=np.int32)
        values = vecs @ weights
        sort = np.argsort(values)
        vecs,values = vecs[sort],values[sort]
        done = np.zeros(len(vecs),dtype=bool)
        for i in range(len(vecs)):
            if done[i]:
                continue
            orbit = ((M @ vecs[i]) % m) @ weights
            label = (m,int(orbit.min()))
            ids = np.searchsorted(values,orbit)
            keep = (ids<len(values)) & (values[np.minimum(ids,len(values)-1)]==orbit)
            for j in np.unique(ids[keep]):
                assert not done[j]
                done[j] = True
                result[m,tuple(map(int,vecs[j]))] = label
    return result

def table(A,nodes,tau):
    M,types = weyl(A,nodes,tau)
    roots = [tuple(map(int,A[i])) for i in nodes]
    seen = set(roots)
    for x in roots:
        for i in nodes:
            y = tuple(a-x[i]*int(b) for a,b in zip(x,A[i]))
            if y not in seen:
                roots.append(y)
                seen.add(y)
    roots = np.array(roots,dtype=np.int32)
    tori = [(torus(w),k) for w,k in types]
    raw = set(v for group,k in tori for v in group)
    labels = classify(M,raw)
    masses = Counter()
    witnesses = {}
    for group,k in tori:
        # Rational-torus counting: the number of rational maximal tori
        # of C(s) equals its number of unipotents, q^|Phi(C(s))|.
        wt = Fraction(k,len(M)*len(group))
        for v in group:
            key = labels[v]
            masses[key] += wt
            witnesses[key] = v
    rows = []
    for key,wt in masses.items():
        m,v = witnesses[key]
        u = q**int(np.count_nonzero((roots @ v)%m==0))
        c = u/wt
        assert c.denominator==1 and int(c)%m==0
        rows.append((key,m,int(c),wt,(m,v)))
    assert sum(masses.values())==1
    size = next(c for _,m,c,wt,v in rows if m==1)
    assert all(size%c==0 for _,_,c,_,_ in rows)
    return M,rows,size

def match(G,H):
    # Weights here are exact masses of whole semisimple-part fibers,
    # not just the weights of their semisimple classes.
    edges = [[j for j,(_,k,d,_,_) in enumerate(H) if k==m and c%d==0]
             for _,m,c,_,_ in G]
    owner = {}
    def augment(i,seen):
        for j in edges[i]:
            if j not in seen:
                seen.add(j)
                if j not in owner or augment(owner[j],seen):
                    owner[j] = i
                    return True
        return False
    return sum((G[i][3] for i in sorted(range(len(G)),key=lambda i:-G[i][3])
                if not augment(i,set())),Fraction())

def scan(name,A,tau,degrees):
    nodes = tuple(range(len(A)))
    W,G,S = table(A,nodes,tau)
    expected = q**sum(d-1 for d in degrees)*prod(
        q**d-(-1 if name=="2E6" and d%2 else 1) for d in degrees)
    assert S==expected and len(G)==q**len(A)
    print(name,"cover order",S,"Weyl order",len(W),"semisimple classes",len(G),flush=True)
    bykey = {k:(c,wt) for k,m,c,wt,v in G}
    output = []
    for i in nodes:
        if tau[i]<i:
            continue
        omit = tuple(sorted({i,tau[i]}))
        subset = tuple(j for j in nodes if j not in omit)
        _,H,hs = table(A,subset,tau)
        actual = classify(W,[v for k,m,c,wt,v in H])
        image = set()
        for k,m,ch,wt,v in H:
            a = actual[v]
            assert a in bykey and bykey[a][0]%ch==0
            image.add(a)
        # |U_P| equals q to the number of positive roots outside the Levi.
        posG = sum(d-1 for d in degrees)
        qpart = hs & -hs
        posL = qpart.bit_length()-1
        ps = hs*q**(posG-posL)
        assert S%ps==0
        absent = [r for r in G if r[0] not in image]
        exact = sum((r[3] for r in absent),Fraction())
        lo = match(G,H)
        assert lo<=exact and (exact*S).denominator==1
        summary = Counter()
        for _,m,c,wt,_ in absent:
            summary[m] += wt
        output.append((exact,omit,summary))
        print("  omit",omit,"degree",S//ps,"Levi classes",len(H),
              "image",len(image),"matching",lo,"exact",exact,
              "below target" if exact<target else "excluded",flush=True)
    exact,omit,summary = min(output,key=lambda t:t[0])
    print("  minimum:",exact,"missing masses by semisimple order",
          [(m,str(w)) for m,w in sorted(summary.items())],flush=True)

A4 = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]],dtype=np.int16)
A6 = 2*np.eye(6,dtype=np.int16)
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    A6[i,j]=A6[j,i]=-1
scan("F4",A4,[0,1,2,3],[2,6,8,12])
scan("E6",A6,list(range(6)),[2,5,6,8,9,12])
scan("2E6",A6,[4,3,2,1,0,5],[2,5,6,8,9,12])
```
