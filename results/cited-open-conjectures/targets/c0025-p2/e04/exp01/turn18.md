```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

# PSL3(7): reconstruct its cyclic marks and find its maximal subgroups
# from normalizers, without assuming a list of maximal subgroup fusions.
start = monotonic()
q, N = 7, 1876896
V = np.arange(343, dtype=np.int16)
digits = np.column_stack((V % 7, V//7 % 7, V//49))
place = np.array([1,7,49], dtype=np.int16)
add = ((digits[:,None,:]+digits[None,:,:]) % 7) @ place
scale = ((np.arange(7)[:,None,None]*digits) % 7) @ place
first = digits[np.arange(343), (digits!=0).argmax(axis=1)]
recip = np.array([0]+[pow(i,-1,7) for i in range(1,7)])
canonical = scale[recip[first],V]
points = np.unique(canonical[1:])
assert len(points)==57
pid = np.full(343,-1,dtype=np.int16)
pid[points] = np.arange(57)
point = pid[canonical]
coeffs = digits[points].T
# A projective matrix has a unique representative with first column
# normalized. Its projective determinant is trivial iff det is a cube, +/-1.
P = np.empty((N,57),dtype=np.uint8)
off = 0
for a in points:
    det = (np.cross(digits[a],digits) @ digits.T) % 7
    b,c = np.where((det==1)|(det==6))
    v = add[scale[coeffs[0],a],scale[coeffs[1],b[:,None]]]
    v = add[v,scale[coeffs[2],c[:,None]]]
    assert np.all(v)
    P[off:off+len(b)] = point[v]
    off += len(b)
assert off==N
del v,det,b,c
B = point[[1,7,49,57]]  # the three coordinate points and (1,1,1)
e, = np.flatnonzero(np.all(P[:,B]==B,axis=1))
P[[0,e]] = P[[e,0]]
A = np.arange(N,dtype=np.int32)
PB = np.ascontiguousarray(P[:,B])
IB = np.empty_like(PB)
for i in range(0,N,8192):
    IB[i:i+8192] = np.argsort(P[i:i+8192],axis=1)[:,B]
cf = 57**np.arange(4,dtype=np.int32)
lu = np.full(57**4,-1,dtype=np.int32)
lu[PB@cf] = A
def ids(v): return lu[v@cf]
assert np.array_equal(ids(PB),A)
def left(s,z): return ids(P[s,PB[z]])
def mult(z,w): return ids(P[z[:,None],PB[w]])
def conj(z,s): return ids(P[z[:,None],P[s,IB[z]]])
@lru_cache(maxsize=4)
def allconj(s): return conj(A,s)
def powers(s):
    pw,t = [0],s
    while t:
        pw.append(int(t))
        t = int(ids(P[t,PB[s]]))
    return np.array(pw,dtype=np.int32)

u,v,w = coeffs
g0 = point[v+7*w+49*u]
g1 = point[(u+v)%7+7*v+49*w]
gi = [int(ids(g[B])) for g in (g0,g1)]
edges = [ids(P[np.ix_(left(s,A),IB[s])]) for s in gi]
graph = csr_matrix((np.ones(2*N,dtype=np.uint8),np.column_stack(edges).ravel(),
                    np.arange(0,2*N+1,2,dtype=np.int32)),shape=(N,N))
cl = connected_components(graph,directed=False)[1]
del graph,edges
er = np.unique(cl,return_index=True)[1]
sizes = np.bincount(cl)
ordc = np.array([len(powers(s)) for s in er])
order = ordc[cl]
cols = []
rcmap = np.full(len(er),-1,dtype=np.int32)
for s in sorted(er,key=lambda s:order[s]):
    if rcmap[cl[s]]>=0: continue
    pw = powers(s)
    prim = pw[[i for i in range(len(pw)) if gcd(i,len(pw))==1]]
    cs = np.unique(cl[prim])
    assert np.all(rcmap[cs]==-1)
    norm,r = divmod(N*len(prim),int(sizes[cs].sum()))
    assert not r and N%norm==0 and norm%len(pw)==0
    rcmap[cs] = len(cols)
    cols.append((int(s),len(pw),len(prim),norm))
rc = rcmap[cl]
def marks(H):
    cnt = np.bincount(rc[H],minlength=len(cols))
    row = []
    for z,(_,_,phi,norm) in zip(cnt,cols):
        m,r = divmod(int(z)*norm,len(H)*phi)
        assert not r
        row.append(m)
    return row
x = []
for i,(s,k,phi,norm) in enumerate(cols):
    row = marks(powers(s))
    assert not any(row[i+1:])
    w,r = divmod(N-sum(z*m for z,m in zip(x,row)),row[i])
    assert not r and w==N//norm*phi
    x.append(w)
assert sum(x)==N and x==np.bincount(rc).tolist()
print("PSL3(7) order",N,"ordinary classes",len(er),"cyclic columns",len(x),
      "spectrum",sorted(set(ordc.tolist())),flush=True)

def closure(gs,limit):
    found = np.zeros(N,dtype=bool)
    found[0] = True
    z = np.array([0],dtype=np.int32)
    total = 1
    while len(z):
        a = np.unique(np.concatenate([left(s,z) for s in gs]))
        z = a[~found[a]]
        found[z] = True
        total += len(z)
        if total>limit: return None
    return np.flatnonzero(found)
def mask(H):
    m = np.zeros(N,dtype=bool)
    m[H] = True
    return m
def compact(H):
    L,gs = np.array([0]),[]
    while len(L)<len(H):
        rest = np.setdiff1d(H,L,assume_unique=True)
        gs.append(int(rest[np.argmax(order[rest])]))
        L = closure(gs,len(H))
        assert L is not None
    return gs
def transport(gs,m):
    z = np.flatnonzero(m[allconj(gs[0])])
    for s in gs[1:]:
        if not len(z): break
        z = z[m[conj(z,s)]]
    return z
def central(gs):
    z = np.flatnonzero(allconj(gs[0])==gs[0])
    for s in gs[1:]:
        z = z[conj(z,s)==s]
    return z

elementary,simple,normalizers = [],[],[]
def register(H,gs,store):
    if any(len(H)==len(L) and len(transport(gs,lm)) for L,_,lm in store): return
    hm = mask(H)
    store.append((H,gs,hm))
    normalizers.append(transport(gs,hm))
for s,k,_,_ in cols:
    if k>1 and all(k%i for i in range(2,isqrt(k)+1)):
        register(powers(s),[s],elementary)
for H,gs,hm in elementary:
    p = order[gs[0]]
    ce,ng = central(gs),transport(gs,hm)
    done = hm.copy()
    for t in ce[order[ce]==p]:
        if done[t]: continue
        done[conj(ng,t)] = True
        L = closure(gs+[t],p*len(H))
        assert L is not None and len(L)==p*len(H)
        register(L,gs+[t],elementary)
print("Elementary abelian subgroup classes",len(elementary),flush=True)

# The proper nonabelian simple groups of order dividing 2^5 3^2 7^3 19
# are L2(7) and L2(8). The latter needs an element of order 9.
assert 9 not in ordc
# Every L2(7) contains the images of this particular generating pair.
aa = bytes([7]+[(-pow(j,-1,7))%7 for j in range(1,7)]+[0])
bb = bytes([(j+1)%7 for j in range(7)]+[7])
identity = bytes(range(8))
sa,sb = [s+bytes(range(8,256)) for s in (aa,bb)]
es,known = [identity],{identity}
for e in es:
    for s in (sa,sb):
        v = e.translate(s)
        if v not in known:
            known.add(v)
            es.append(v)
assert len(es)==168
tests = []
for w in ("ab","abb","ababb","abbb","abababb","ababbabb","ababbabbb","ababbababb"):
    t = identity
    for ch in w: t = t.translate(sa if ch=="a" else sb)
    v,k = t,1
    while v!=identity:
        v = v.translate(t+bytes(range(8,256)))
        k += 1
    tests.append((w,k))
for a in er[ordc==2]:
    cand = np.flatnonzero(order==7)
    for w,k in tests:
        if not len(cand): break
        v = np.zeros_like(cand)
        for ch in w: v = left(a,v) if ch=="a" else mult(cand,v)
        cand = cand[order[v]==k]
    done = np.zeros(N,dtype=bool)
    ce = central([a])
    for b in cand:
        if done[b]: continue
        done[conj(ce,b)] = True
        H = closure([a,b],168)
        if H is not None and len(H)==168:
            register(H,[a,b],simple)
# A minimal normal subgroup of a maximal subgroup is elementary abelian
# or a product of simple factors. Here 168^2 does not divide N.
assert N%(168**2)!=0
maxima,results = [],[]
for H in sorted(normalizers,key=len,reverse=True):
    assert len(H)<N
    gs = compact(H)
    if any(len(transport(gs,m)) for m in maxima): continue
    maxima.append(mask(H))
    row = marks(H)
    assert sum(m*w for m,w in zip(row,x))==N and row[0]==N//len(H)
    omitted = [(j,cols[j][1],w) for j,(m,w) in enumerate(zip(row,x)) if not m]
    D = sum(w for _,_,w in omitted)
    assert D==N-np.isin(cl,np.unique(cl[H])).sum()
    results.append((row[0],D))
    if 325*D<=89*N:
        print("CANDIDATE H generators on lexicographically encoded projective points",
              P[gs].tolist(),"index",row[0],"omitted",omitted,"margin",89*N-325*D)
print("PSL3(7) maximal (index,D)",sorted(results),"minimum",Fraction(min(d for _,d in results),N),
      "seconds",round(monotonic()-start,1))
```
