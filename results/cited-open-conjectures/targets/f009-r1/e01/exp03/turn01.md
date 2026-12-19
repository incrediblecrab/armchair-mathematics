```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import gzip
import json
import tempfile
import numpy as np

def r(p):
    a,b,z,h = p
    return (-b,a-b,z,h)

def s(p):
    a,b,z,h = p
    return (-b,-a,-z,h)

def images(p):
    q = s(p)
    return (p,r(p),r(r(p)),q,r(q),r(r(q)))

base = set(images((1,0,1,0))) | set(images((1,0,1,1)))
orbit_seeds = {}
for a,b,j in product(range(-2,3),range(-2,3),range(-1,3)):
    orbit_seeds.setdefault(frozenset(images((a,b,0,j))), (a,b,j))
orbits = list(orbit_seeds)
print("Middle orbits:", len(orbits), "seeds (a,b,j):", list(orbit_seeds.values()), flush=True)

@lru_cache(None)
def quads(n):
    return np.array(list(combinations(range(n),4)), dtype=np.int64)

def facets(V):
    # Every facet of a full-dimensional 4-polytope contains an independent quadruple.
    I = quads(len(V))
    U = V[I[:,0]]
    X,Y,Z = (V[I[:,k]]-U for k in (1,2,3))
    def det(i,j,k):
        return (X[:,i]*(Y[:,j]*Z[:,k]-Y[:,k]*Z[:,j])
                - X[:,j]*(Y[:,i]*Z[:,k]-Y[:,k]*Z[:,i])
                + X[:,k]*(Y[:,i]*Z[:,j]-Y[:,j]*Z[:,i]))
    N = np.column_stack([det(1,2,3),-det(0,2,3),det(0,1,3),-det(0,1,2)])
    b = (N*U).sum(axis=1)
    E = N@V.T-b[:,None]
    lo,hi = E.min(axis=1),E.max(axis=1)
    S = np.column_stack([N,b])
    S = np.concatenate([S[(hi==0)&(lo<0)], -S[(lo==0)&(hi>0)]])
    S //= np.gcd.reduce(np.abs(S),axis=1)[:,None]
    return np.unique(S,axis=0)

@lru_cache(None)
def box(lower,upper):
    axes = [np.arange(a,b+1,dtype=np.int64) for a,b in zip(lower,upper)]
    return np.stack(np.meshgrid(*axes,indexing="ij"),axis=-1).reshape(-1,len(axes))

def face_test(V,H):
    pts = list(map(tuple,V.tolist()))
    index = {p:i for i,p in enumerate(pts)}
    perms = list(zip(*[[index[q] for q in images(p)] for p in pts]))
    N,b = H[:,:4],H[:,4]
    inc = V@N.T == b
    facetsets = [frozenset(np.flatnonzero(c).tolist()) for c in inc.T]
    faces = {frozenset(range(len(V))):(4,())}
    faces.update({f:(3,(i,)) for i,f in enumerate(facetsets)})
    for i,k in combinations(range(len(H)),2):
        f = facetsets[i] & facetsets[k]
        if len(f)<3 or f in faces:
            continue
        q = V[sorted(f)]
        W = q-q[0]
        u = W[1]
        l = np.flatnonzero(u)[0]
        if np.any(u[l]*W != W[:,l,None]*u):
            faces[f] = (2,(i,k))

    grid = box(tuple(V.min(0)),tuple(V.max(0)))
    slack = b-grid@N.T
    inside = (slack>=0).all(axis=1)
    grid,slack = grid[inside],slack[inside]
    interior = grid[(slack>0).all(axis=1)]
    fixed = np.array([[q==p for q in images(p)] for p in map(tuple,grid.tolist())])
    seen,cert = set(),[]
    for f,(d,fs) in sorted(faces.items(),key=lambda kv:(-kv[1][0],sorted(kv[0]))):
        if f in seen:
            continue
        translates = [frozenset(p[i] for i in f) for p in perms]
        assert all(t in faces for t in translates)
        seen.update(translates)
        stab = [g for g,t in enumerate(translates) if t==f]
        ok = fixed[:,stab].all(axis=1)
        for k in fs:
            ok &= (slack[:,k]==0)
        hits = np.flatnonzero(ok)
        if not len(hits):
            return None,(d,len(stab)),None
        cert.append([d,sorted(f),stab,grid[hits[0]].tolist()])
    assert seen==set(faces)
    return cert,None,interior

def counts(V,H,m):
    # Slice by (x1,z,h); the allowed x2 form one closed integer interval.
    low,high = V.min(0)*m,V.max(0)*m
    idx = [0,2,3]
    Q = box(tuple(low[idx]),tuple(high[idx]))
    x,z,h = Q.T
    L = np.full(len(Q),low[1])
    U = np.full(len(Q),high[1])
    ok = np.ones(len(Q),dtype=bool)
    for a,b,c,d,e in H:
        v = m*e-a*x-c*z-d*h
        if b>0:
            np.minimum(U,v//b,out=U)
        elif b<0:
            np.maximum(L,-(v//(-b)),out=L)
        else:
            ok &= v>=0
    return (int(np.maximum(U-L+1,0)[ok].sum()),
            int(np.count_nonzero(ok&(z==0)&(L<=-x)&(-x<=U))),
            int(np.count_nonzero(ok&(x==0)&(L<=0)&(0<=U))))

def characters(V,H,interior):
    e,f,g = map(list,zip((1,1,1),*(counts(V,H,m) for m in range(1,5))))
    # P_s is a half-integral polygon, so (1-t^2)^3 Ehr(P_s) has degree <=5.
    # Since the s-denominator is (1-t^2)^3/(1+t), B_5=0 certifies the entire tail.
    a,b,c,d,k = H.T
    bounds = V.min(0)*5,V.max(0)*5
    Q = box((bounds[0][0],bounds[0][3]),(bounds[1][0],bounds[1][3]))
    f.append(int(np.count_nonzero((Q@np.stack([a-b,d]) <= 5*k).all(axis=1))))
    A = np.convolve(e,[1,-5,10,-10,5,-1])[:5]
    B = np.convolve(f,[1,-1,-2,2,1,-1])[:6]
    hstar = np.convolve(g,[1,-3,3,-1])[:5]
    assert list(hstar[3:])==[0,0]
    C = np.convolve(hstar[:3],[1,1,1])
    assert B[5]==0
    B = B[:5]
    assert (A[4],B[4],C[4]) == (
        len(interior),
        sum(p==s(p) for p in map(tuple,interior.tolist())),
        sum(p==r(p) for p in map(tuple,interior.tolist())))
    numer = np.stack([A+3*B+2*C,A-3*B+2*C,2*(A-C)],axis=1)
    assert np.all(numer%6==0)
    return {"counts":[e,f,g],"ABC":[A.tolist(),B.tolist(),C.tolist()],
            "multiplicities":(numer//6).tolist()}

# Each saved face row is [dimension, generator indices, stabilizer indices, witness].
# Group order for indices: 1,r,r^2,s,rs,r^2s.
out = tempfile.NamedTemporaryFile(prefix="s3_face_witnesses_",suffix=".jsonl.gz",delete=False)
path = out.name
out.close()
cache = {}
records = []
raw = Counter()
by_size = {1:set(),2:set()}
rejected = Counter()
negatives = []
example = None
with gzip.open(path,"wt",encoding="utf-8") as file:
    for size in (1,2):
        for inds in combinations(range(len(orbits)),size):
            gens = base.union(*(orbits[i] for i in inds))
            V = np.array(sorted(gens),dtype=np.int64)
            H = facets(V)
            key = H.tobytes()
            if key not in cache:
                cert,fail,interior = face_test(V,H)
                hull_id = len(cache)
                cache[key] = (hull_id,cert is not None)
                if cert is None:
                    rejected[fail] += 1
                else:
                    rec = characters(V,H,interior)
                    rec["seeds"] = [orbit_seeds[orbits[i]] for i in inds]
                    rec["hull_id"] = hull_id
                    rec["face_orbits"] = len(cert)
                    records.append(rec)
                    full = dict(rec,generators=V.tolist(),facets=H.tolist(),witnesses=cert)
                    file.write(json.dumps(full,separators=(",",":"))+"\n")
                    if min(map(min,rec["multiplicities"]))<0:
                        negatives.append(full)
                    if example is None or sum(rec["ABC"][0])<sum(example["ABC"][0]):
                        example = full
            hull_id,valid = cache[key]
            by_size[size].add((hull_id,valid))
            raw[size,valid] += 1
        print("Finished orbit count",size,"parameter tallies",dict(raw),
              "distinct hulls at this size",len(by_size[size]),
              "valid distinct at this size",sum(v for _,v in by_size[size]),flush=True)

print("Distinct hulls, valid, negative:",len(cache),len(records),len(negatives))
print("First failed face (dimension,stabilizer order), distinct hull tallies:",dict(rejected))
print("Valid-hull certificate archive:",path)
if records:
    mult = np.array([a["multiplicities"] for a in records])
    print("Multiplicity minima by degree (triv,sign,std):",mult.min(axis=0).tolist())
    print("Multiplicity maxima by degree (triv,sign,std):",mult.max(axis=0).tolist())
    print("Zero counts by degree (triv,sign,std):",(mult==0).sum(axis=0).tolist())
    print("Total face-orbit witnesses:",sum(a["face_orbits"] for a in records))
    print("Least normalized volume valid example:",json.dumps(example,separators=(",",":")))
if negatives:
    print("NEGATIVE CERTIFICATE:",json.dumps(negatives[0],separators=(",",":")))
```
