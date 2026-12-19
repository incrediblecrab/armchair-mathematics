```python
from itertools import product, accumulate
from functools import lru_cache
from math import gcd
import gzip, json, tempfile
import numpy as np
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

P = 65537

@lru_cache(None)
def compositions(h):
    return [(a,b,c,h-a-b-c) for a in range(h+1)
            for b in range(h-a+1) for c in range(h-a-b+1)]

@lru_cache(None)
def labels(x, y, e, f):
    result = []
    for a,b in product(compositions(x), compositions(y)):
        B = tuple(zip(a,b))
        if tuple((i+j)%2 for i,j in B) != (1,1,0,0):
            continue
        if B[0] > B[1] or B[2] > B[3]:
            continue
        if (e == -1 and B[0] == B[1]) or (f == -1 and B[2] == B[3]):
            continue
        result.append(B)
    return sorted(result)

def canonical(A,e,f):
    A = list(A)
    sign = 1
    for i,s in ((0,e),(2,f)):
        if A[i] == A[i+1] and s == -1:
            return None,0
        if A[i] > A[i+1]:
            A[i],A[i+1] = A[i+1],A[i]
            sign *= s
    return tuple(A),sign

def matrices(e,f):
    cols = labels(5,5,e,f)
    index = {B:i for i,B in enumerate(cols)}
    rows = [(u,k-u,B) for k in (2,4,6,8)
            for u in range(max(0,k-5),min(k,5)+1)
            for B in labels(5-u,5-k+u,e,f)]
    C = np.zeros((len(rows),len(cols)),dtype=np.int64)
    L = np.zeros_like(C)
    for i,(u,v,B) in enumerate(rows):
        for j,(a,b) in enumerate(B):
            A = list(B)
            A[j] = a+u,b+v
            A,s = canonical(A,e,f)
            if s:
                C[i,index[A]] += s
                L[i,index[A]] += s*(a+b)
    return rows,cols,C,L

def dm(a):
    d = {}
    for i,row in enumerate(a):
        js = np.flatnonzero(row)
        if len(js):
            d[i] = {int(j):ZZ(int(row[j])) for j in js}
    return DomainMatrix(d,tuple(a.shape),ZZ)

def primitive_rows(M):
    if not M.shape[0]:
        return M
    out = []
    for row in M.to_list():
        vals = list(map(int,row))
        g = gcd(*vals)
        out.append([x//g for x in vals] if g else vals)
    return DomainMatrix.from_list(out,ZZ).to_sparse()

def mod_screen(A,r):
    A = A.copy() % P
    m,n = A.shape
    row_ids = list(range(m))
    pc, det, witness = [],1,None
    for j in range(n):
        h = len(pc)
        nz = np.flatnonzero(A[h:,j])
        if not len(nz):
            continue
        i = h+int(nz[0])
        if i != h:
            A[[h,i]] = A[[i,h]]
            row_ids[h],row_ids[i] = row_ids[i],row_ids[h]
        p = int(A[h,j])
        det = det*p % P
        pc.append(j)
        if len(pc) == r+1:
            witness = dict(row_indices=row_ids[:h+1],col_indices=pc.copy(),
                           determinant_mod_65537=det)
        factors = A[h+1:,j]*pow(p,-1,P) % P
        A[h+1:,j:] = (A[h+1:,j:]-factors[:,None]*A[h,j:]) % P
    return len(pc),witness

archive = {
    "basis": "Divided powers. In each pair (12),(34) sort exponent pairs "
             "lexicographically. Omit equal pairs for a negative swap sign. "
             "Orbit vector has coefficient +1 on its representative, and "
             "coefficient equal to the swap character on each distinct image.",
    "indices": "Zero-based; rows are (dx,dy,target representative).",
    "sectors": {}
}
work = []
for e,f in product((1,-1),repeat=2):
    rows,cols,Cnp,Lnp = matrices(e,f)
    C,L = dm(Cnp),dm(Lnp)
    K = primitive_rows(C.nullspace())
    k,n = K.shape
    r = n-k
    assert not C.matmul(K.transpose()).to_dok()
    screens = {}
    for q in (1,2):
        rank,witness = mod_screen(Cnp+q*Lnp,r)
        screens[q] = dict(rank=rank,larger_minor=witness)
        if witness:
            print("LOSS MINOR",e,f,q,witness,flush=True)
    H = L.matmul(K.transpose())
    on_kernel = H.rank() if k else 0
    obstruction = C.hstack(H).rank()-r if k else 0
    rec = dict(rows=rows,cols=cols,classical_rank=r,screens=screens,
               rank_L_on_K=on_kernel,first_obstruction_rank=obstruction)
    archive["sectors"][str((e,f))] = rec
    work.append((e,f,C,L,K,rec))
    print("SCREEN signs, shape, Q-rank, nullity, mod ranks at 1/2, "
          "rank(L|K), obstruction:", (e,f),C.shape,r,k,
          [screens[q]["rank"] for q in (1,2)],on_kernel,obstruction,flush=True)

# Turn ties into a formal test. Seek dependencies sum_i V_i = 0 with
# V_i in ker A(i), whose V_0 components span the classical kernel.
for e,f,C,L,K0,rec in work:
    k,n = K0.shape
    if not k or any(s["larger_minor"] for s in rec["screens"].values()):
        continue
    Ks = [K0]
    for t in range(1,13):
        Kt = primitive_rows((C + L.scalarmul(ZZ(t))).nullspace())
        Ks.append(Kt)
        S = Ks[1] if t == 1 else S.vstack(Kt)
        posrank = S.rank()
        allS = K0.vstack(S)
        gap = allS.rank()-posrank
        print("LIFT signs, last node, dim positive span, classical gap:",
              (e,f),t,posrank,gap,flush=True)
        if gap:
            continue
        D = primitive_rows(allS.transpose().nullspace())
        first = D.extract(list(range(D.shape[0])),list(range(k)))
        _,piv = first.transpose().rref()
        assert len(piv) == k
        ends = [0]+list(accumulate(X.shape[0] for X in Ks))
        V = [D.extract(list(piv),list(range(ends[i],ends[i+1]))).matmul(X)
             for i,X in enumerate(Ks)]
        F = [DomainMatrix.zeros((k,n),ZZ) for _ in range(t+1)]
        for i,Vi in enumerate(V):
            coeff = [1]
            for j in range(t+1):
                if i != j:
                    new = [0]*(len(coeff)+1)
                    for h,c in enumerate(coeff):
                        new[h] -= j*c
                        new[h+1] += c
                    coeff = new
            for h,c in enumerate(coeff):
                F[h] = F[h]+Vi.scalarmul(ZZ(c))
        assert not F[-1].to_dok()
        while F and not F[-1].to_dok():
            F.pop()
        assert F and F[0].rank() == k
        for h in range(len(F)+1):
            Z = DomainMatrix.zeros((C.shape[0],k),ZZ)
            if h < len(F):
                Z = Z + C.matmul(F[h].transpose())
            if h:
                Z = Z + L.matmul(F[h-1].transpose())
            assert not Z.to_dok()
        # Save primitive integer coefficient arrays, ascending in q degree.
        arr = [[[int(x) for x in row] for row in X.to_list()] for X in F]
        for j in range(k):
            g = gcd(*(x for a in arr for x in a[j]))
            for a in arr:
                a[j] = [x//g for x in a[j]]
        rec.update(lift_nodes=list(range(t+1)),positive_span_rank=posrank,
                   lift_coefficients=arr)
        print("VERIFIED polynomial lifts: signs, number, max degree, "
              "rank at zero:",(e,f),k,len(F)-1,F[0].rank(),flush=True)
        break

with tempfile.NamedTemporaryFile(prefix="g24-mixed-55-",suffix=".json.gz",
                                 dir=".",delete=False) as out:
    with gzip.GzipFile(fileobj=out,mode="wb") as stream:
        stream.write(json.dumps(archive,separators=(",",":")).encode())
print("Orbit labels, signed convention, screens and certificates:",out.name)
```
