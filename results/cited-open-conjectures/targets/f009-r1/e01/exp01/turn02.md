```python
from itertools import combinations, batched
from math import comb
from collections import Counter
import base64, zlib
import numpy as np

def act(w, g):
    return sum(((w >> (i ^ g)) & 1) << i for i in range(4)) | (
        (((w & 16) << 1) | ((w & 32) >> 1)) if g & 2 else w & 48)

O = sorted({tuple(sorted({act(w,g) for g in range(4)})) for w in range(64)})
combos = [(0,)+c for k in (3,4,5) for c in combinations(range(1,24),k)]
bitmap = 'c-rljF%G~W2t|P~IQ9r0#iQAqH@2yXiH(+YQ2XDaIOzxB69E%U<lP;}xc3yKYAr$;`fJ%B%p9bADc5uPWtHsR?IGmaQKZL4Z1h{@=#BpywAJsPaYAWiJ4j|ntM-DS>LC4RrFVqF;+&fmeGa@E0KXca^5)mO$KwvK2s;VDtQ?iN25J'
valid = np.unpackbits(np.frombuffer(zlib.decompress(base64.b85decode(bitmap)),dtype=np.uint8),bitorder='little')
good = [I for I,bit in zip(combos,valid) if bit]
assert Counter(map(len,good)) == {5:8,6:41}
X = np.array([[(w>>i)&1 for i in range(6)] for w in range(64)],dtype=np.int32)

def facets(S):
    # Every facet contains six affinely independent vertices. Compute signed
    # 5x5 cofactors of their differences by exact integer Laplace expansion.
    out = set()
    for block in batched(combinations(range(len(S)),6),2048):
        T = S[np.array(block)]
        D = T[:,1:] - T[:,:1]
        minors = {(j,):D[:,0,j] for j in range(6)}
        for k in range(2,6):
            minors = {J:sum((-1)**(k-1+i)*D[:,k-1,j]*minors[J[:i]+J[i+1:]]
                            for i,j in enumerate(J))
                      for J in combinations(range(6),k)}
        N = np.stack([(-1)**j*minors[tuple(i for i in range(6) if i!=j)]
                      for j in range(6)],axis=1)
        h = (N*T[:,0]).sum(axis=1)
        delta = N@S.T-h[:,None]
        lo,hi = delta.min(axis=1),delta.max(axis=1)
        for mask,sign in [((hi==0)&(lo<0),1),((lo==0)&(hi>0),-1)]:
            E = sign*np.column_stack((N[mask],h[mask]))
            if len(E):
                E //= np.gcd.reduce(np.abs(E[:,:6]),axis=1)[:,None]
                out.update(map(tuple,np.unique(E,axis=0).tolist()))
    E = np.array(sorted(out),dtype=np.int32)
    assert np.all(S@E[:,:6].T <= E[:,6])
    return E[:,:6], E[:,6]

def face_certificate(W,S,A,b):
    def mask(ws): return sum(1<<w for w in ws)
    fm = [mask(w for w,x in zip(W,col) if x) for col in (S@A.T==b).T]
    faces = {mask(W)}
    todo = list(faces)
    while todo:
        q = todo.pop()
        for f in fm:
            z = q & f
            if z.bit_count() >= 3 and z not in faces:
                faces.add(z)
                todo.append(z)
    cert = []
    for q in sorted(faces):
        words = [w for w in W if (q>>w)&1]
        images = [mask(act(w,g) for w in words) for g in range(4)]
        assert all(z in faces for z in images)
        if q != min(images): continue
        H = [g for g,z in enumerate(images) if z==q]
        witnesses = [w for w in words if all(act(w,g)==w for g in H)]
        assert witnesses, (W,words,H)
        cert.append((hex(q),witnesses[0]))
    return cert

parts = [
    [(0,),(1,),(2,),(3,),(4,),(5,)],
    [(0,1),(2,3),(4,),(5,)],
    [(0,2),(1,3),(4,5)],
    [(0,3),(1,2),(4,5)],
]
H = np.array([[(-1)**((j&g).bit_count()) for g in range(4)] for j in range(4)])
grids = {}
def count(A,b,m,r):
    if (m,r) not in grids:
        grids[m,r] = np.indices((m+1,)*r,dtype=np.int32).reshape(r,-1).T.copy()
    pts = grids[m,r]
    return sum(np.count_nonzero(np.all(pts[k:k+4096]@A.T <= m*b,axis=1))
               for k in range(0,len(pts),4096))

def traces(A,b,W):
    F, Ls = [], []
    for g,part in enumerate(parts):
        r = len(part)
        B = np.column_stack([A[:,cy].sum(axis=1) for cy in part]).astype(np.int32)
        use = np.maximum(B,0).sum(axis=1)>b
        B,c = B[use],b[use]
        top = 6 if g==0 else 2*r+1
        L = [count(B,c,m,r) for m in range(top+1)]
        assert L[0]==1 and L[1]==sum(act(w,g)==w for w in W)
        D = np.array([1,-1])
        for cy in part:
            D = np.convolve(D,[1]+[0]*(len(cy)-1)+[-1])
        f = np.convolve(L,D)[:7]
        if g:
            # Period divides two. (1-t²)^(r+1) times the fixed-point
            # series has degree <= 2r+1, so this checks the entire tail.
            num = [sum((-1)**j*comb(r+1,j)*L[m-2*j] for j in range(m//2+1))
                   for m in range(2*r+2)]
            e = 1+sum(len(cy)==1 for cy in part)
            predicted = np.convolve(f,[comb(e,j) for j in range(e+1)])
            assert np.array_equal(np.trim_zeros(predicted,'b'),np.trim_zeros(num,'b')), (W,g,num,f)
        F.append(f)
        Ls.append(L)
    return np.array(F).T, Ls

results = []
hits = []
face_orbits = 0
for batch in batched(good,32):
    for I in batch:
        reps = tuple(O[j][0] for j in I)
        W = sorted(w for j in I for w in O[j])
        S = X[W]
        A,b = facets(S)
        cert = face_certificate(W,S,A,b)
        face_orbits += len(cert)
        F,L = traces(A,b,W)
        U = F@H.T
        assert np.all(U%4==0)
        mult = U//4
        results.append((reps,F,mult,L))
        for i,j in np.argwhere(mult<0):
            hits.append((reps,int(i),int(j),int(mult[i,j])))
            if len(hits)==1:
                print("FIRST HIT: orbit reps, degree, character mask, multiplicity:",hits[0])
                print("fixed counts g=0,1,2,3:",L)
                print("trace row:",F[i].tolist(),"four signed sums:",U[i].tolist())
                print("face certificate (hex word-set mask, fixed word):",cert,flush=True)
    print("screened",len(results),"of",len(good),flush=True)

M = np.stack([x[2] for x in results])
print("verified face-orbit witnesses over all classes:",face_orbits)
print("negative multiplicities:",hits)
for i in range(7):
    m = M[:,i,:]
    print("degree",i,"min by character",m.min(axis=0).tolist(),"max",m.max(axis=0).tolist(),
          "zero entries",int((m==0).sum()),"/",m.size)
sample = min(results,key=lambda z:(-int(z[1][3,0]),z[0]))
print("sample orbit reps:",sample[0],"fixed counts:",sample[3])
print("sample trace rows degrees 0..6:",sample[1].tolist())
print("sample multiplicity rows degrees 0..6:",sample[2].tolist())
```
