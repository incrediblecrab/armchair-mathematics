```python
import itertools as it
import time
from fractions import Fraction
from functools import cache

import numpy as np
from scipy.sparse import coo_matrix, csr_matrix

# Exhaust the same pencil's 13-atom masks; independently recover H* via Props. 4.6-4.7.
start = time.monotonic()
inv = np.array([0, 1, 3, 2, 4], dtype=np.int8)

@cache
def gb(n, k):
    if k < 0 or k > n:
        return 0
    return 1 if k == 0 else gb(n-1, k-1) + 5**k * gb(n-1, k)

class Grass:
    def __init__(self, n, r):
        self.n, self.r, self.chart, self.size = n, r, {}, 0
        for p in it.combinations(range(n), r):
            free = [(i,j) for i in range(r) for j in range(p[i]+1,n) if j not in p]
            I = np.array([i for i,j in free],dtype=int)
            J = np.array([j for i,j in free],dtype=int)
            pw = 5**np.arange(len(free),dtype=np.int32)
            end = self.size + 5**len(free)
            self.chart[p] = self.size,end,I,J,pw
            self.size = end
        assert self.size == gb(n,r)

    def decode(self, p, ids):
        off,end,I,J,pw = self.chart[p]
        M = np.zeros((len(ids),self.r,self.n),dtype=np.int8)
        M[:,np.arange(self.r,dtype=int),list(p)] = 1
        M[:,I,J] = ((ids-off)[:,None]//pw)%5
        return M

    def encode(self, p, M):
        off,end,I,J,pw = self.chart[p]
        return off + M[...,I,J] @ pw

    def batches(self, ids, limit):
        for p,(off,end,*_) in self.chart.items():
            first,last = np.searchsorted(ids,[off,end])
            for i in range(first,last,limit):
                s = slice(i,min(i+limit,last))
                yield p,s,ids[s]

def partition(g):
    rep = np.arange(g.size,dtype=np.int32)
    lab = rep
    for t in range(6):
        h = 2*(t%3)
        diag = np.ones(6,dtype=np.int8)
        diag[h:h+2] = [2,3]
        img = np.empty_like(rep)
        for p,s,ix in g.batches(rep,8192):
            off,end,I,J,pw = g.chart[p]
            if t < 3:
                fac = diag[J]*inv[diag[np.asarray(p,dtype=int)[I]]]%5
                d = (((ix-off)[:,None]//pw)%5).astype(np.int8)
                img[s] = off + ((d*fac)%5) @ pw
                continue
            M = g.decode(p,ix)
            M[:,:,[h,h+1]] = M[:,:,[h+1,h]]
            out = img[s]
            if h in p and h+1 in p:
                i = p.index(h)
                M[:,[i,i+1]] = M[:,[i+1,i]]
                out[:] = g.encode(p,M)
            elif h in p:
                i = p.index(h)
                nz = M[:,i,h] != 0
                shift = tuple(h+1 if j==h else j for j in p)
                out[~nz] = g.encode(shift,M[~nz])
                A = M[nz].copy()
                row = A[:,i]*inv[A[:,i,h],None]%5
                A = (A-A[:,:,h,None]*row[:,None])%5
                A[:,i] = row
                out[nz] = g.encode(p,A)
            elif h+1 in p:
                out[:] = g.encode(tuple(h if j==h+1 else j for j in p),M)
            else:
                out[:] = g.encode(p,M)
        k = np.arange(len(rep),dtype=np.int32)
        perm = lab[img]
        sq = perm[perm]
        least = np.minimum(k,perm)
        if t < 3:
            assert np.array_equal(sq[sq],k)
            least = np.minimum(least,least[sq])
        else:
            assert np.array_equal(sq,k)
        lead = least == k
        mapping = (np.cumsum(lead,dtype=np.int32)-1)[least]
        rep,lab = rep[lead],mapping[lab]
    return rep,lab,np.bincount(lab)

gs = [Grass(6,r) for r in range(7)]
R,L,SZ = map(list,zip(*(partition(g) for g in gs)))
C = {}
for r in range(1,7):
    C[r,0] = csr_matrix(np.ones((len(R[r]),1),dtype=np.int64))
    if r > 1:
        inside = Grass(r,r-1)
        rr,cc = [],[]
        for k,(lo,hi,*_) in inside.chart.items():
            T = inside.decode(k,np.arange(lo,hi,dtype=np.int32))
            for p,s,ix in gs[r].batches(R[r],max(1,min(2048,32768//len(T)))):
                M = gs[r].decode(p,ix)
                B = (T[None] @ M[:,None])%5
                ids = gs[r-1].encode(tuple(p[j] for j in k),B)
                rr.append(np.repeat(np.arange(s.start,s.stop,dtype=np.int32),len(T)))
                cc.append(L[r-1][ids].ravel())
        i,j = np.concatenate(rr),np.concatenate(cc)
        C[r,r-1] = coo_matrix((np.ones(len(i),dtype=np.int64),(i,j)),
                               shape=(len(R[r]),len(R[r-1]))).tocsr()
        for u in range(r-2,0,-1):
            A = C[r,r-1] @ C[r-1,u]
            assert not np.any(A.data % gb(r-u,1))
            A.data //= gb(r-u,1)
            C[r,u] = A
    for u in range(r):
        A = C[r,u]
        assert np.all(A.sum(axis=1)==gb(r,u))
        assert np.array_equal(A.T @ SZ[r],gb(6-u,r-u)*SZ[u])

def atom(a,b):
    return min((a%5,b%5),(-a%5,-b%5))

atoms = sorted({atom(a,b) for a,b in it.product(range(5),repeat=2)})
P = np.zeros((len(R[1]),13),dtype=np.int64)
for p,s,ix in gs[1].batches(R[1],8192):
    for i,(u,v,w,x,y,z) in enumerate(gs[1].decode(p,ix)[:,0].tolist(),s.start):
        P[i,atoms.index(atom(u*v+y*z,w*x+y*z))] = 1
hist = [np.zeros((1,13),dtype=np.int16),P.astype(np.int16)]
hist += [(C[r,1] @ P).astype(np.int16) for r in range(2,7)]
assert sorted(hist[6][0].tolist()) == [246]+[280]*6+[330]*6

# Permute the products (u1*u2,v1*v2,-w1*w2) and apply a simultaneous similitude.
canonical = np.arange(8192,dtype=np.int32)
allbits = (canonical[:,None] >> np.arange(13)) & 1
for p in it.permutations(range(3)):
    for scale in (1,2):
        image = []
        for a,b in atoms:
            v = (a,b,0)
            image.append(atoms.index(atom(scale*(v[p[0]]-v[p[2]]),
                                         scale*(v[p[1]]-v[p[2]]))))
        assert len(set(image))==13
        canonical = np.minimum(canonical,allbits @ (1<<np.array(image)))
reps = np.unique(canonical[1:])
print("orbits by rank:",[len(v) for v in R],"nonempty mask orbits:",len(reps),flush=True)

def batch(mask_ids):
    k = len(mask_ids)
    bits = allbits[mask_ids].T.astype(np.int16)
    count = [h @ bits for h in hist]
    Y = [np.zeros((1,3,k),dtype=np.int64)]
    Y[0][:,0,:] = 1
    tail = np.zeros((1,3,k),dtype=np.int64)
    for r in range(1,7):
        cover = C[r,r-1]
        keep = count[r] > np.maximum.reduceat(count[r-1][cover.indices],
                                               cover.indptr[:-1],axis=0)
        # Y[r] holds the first three coefficients of (-1)^r F* on retained flats.
        Z = np.zeros((len(R[r]),3,k),dtype=np.int64)
        for s in range(r):
            d = r-s
            W = (C[r,s] @ Y[s].reshape(len(R[s]),3*k)).reshape(len(R[r]),3,k)
            for e in range(min(2,d)+1):
                Z[:,e:,:] -= W[:,:3-e,:]
            if r==6 and d<=2:
                tail[:,d:,:] += W[:,:3-d,:]
        Z *= keep[:,None,:]
        Y.append(Z)
    h0,h1,h2 = (Y[6]+tail)[0]
    a = h0
    b = h1-5*a
    c = h2-10*a-3*b
    return {int(m):tuple(map(int,t)) if ok else None
            for m,t,ok in zip(mask_ids,zip(a,b,c),keep[0])}

out = {}
for i in range(0,len(reps),12):
    out.update(batch(reps[i:i+12]))
results = {m:out[int(canonical[m])] for m in range(1,8192)}
assert results[8191][0] == 5**15
assert results[6886] == (15487620245,22392795270,5397011760)
assert results[255] == (15869140625,22322792500,5183827200)
assert results[2040] == (16346520560,23239530915,5501632020)

def ratio(v):
    a,b,c = v
    return Fraction(4*a*c,b*b)

def delta(v):
    a,b,c = v
    return b*b-4*a*c

rank6 = {m:v for m,v in results.items() if v is not None}
positive = sum(min(v)>0 for v in rank6.values())
neg = [m for m,v in rank6.items() if delta(v)<0]
best = max(map(ratio,rank6.values()))
minimum = min(map(delta,rank6.values()))
maximizers = [m for m,v in rank6.items() if ratio(v)==best]
print("rank six / all coefficients positive / negative discriminants:",
      len(rank6),positive,len(neg))
print("global maximum:",str(best),float(best),"all attaining masks:",maximizers)
print("global minimum discriminant:",minimum,"all attaining masks:",
      [m for m,v in rank6.items() if delta(v)==minimum])
fibres = {}
for j,(a,b) in enumerate(atoms[1:],1):
    ray = (a*pow(b,-1,5)%5) if b else 5
    fibres[ray] = fibres.get(ray,0) | 1<<j
def splits(m):
    return sum((m&f) not in (0,f) for f in fibres.values())
for s in range(7):
    members = [m for m in rank6 if splits(m)==s]
    if members:
        w = max(members,key=lambda m:ratio(rank6[m]))
        print("split fibres/count/best mask/exact ratio:",s,len(members),w,str(ratio(rank6[w])))
for m in dict.fromkeys([maximizers[0]]+neg[:1]):
    a,b,c = rank6[m]
    print("extremizer:",m,[v for j,v in enumerate(atoms) if m>>j&1],
          "points:",int(hist[6][0] @ allbits[m]),"gamma:",(a,b,c),
          "H* ascending first half:",(a,5*a+b,10*a+3*b+c),"Delta:",delta((a,b,c)))
    for label,(d,e,f) in [("single",results[255]),("previous joint",(15739410250,22724002610,5466716280)),
                          ("coarse",results[6886])]:
        print("signed ratio cross difference vs",label,4*a*c*e**2-4*d*f*b**2)
print("seconds:",round(time.monotonic()-start,1),flush=True)
```
