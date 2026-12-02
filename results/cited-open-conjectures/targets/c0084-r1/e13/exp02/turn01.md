```python
import numpy as np
from collections import Counter

# Bourbaki E8. We index vertices by p in W^J; the actual start is x=w0*p.
I = np.eye(8, dtype=np.int16)
C = 2*I
for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    C[i-1,j-1] = C[j-1,i-1] = -1

def orbit(seed, step):
    v = [seed.copy()]
    ix = {seed.tobytes(): 0}
    depth = [0]
    simple = []
    for k,a in enumerate(v):
        row = []
        for j in range(8):
            b = step(a,j)
            key = b.tobytes()
            if key not in ix:
                ix[key] = len(v)
                v.append(b)
                depth.append(depth[k]+1)
            row.append(ix[key])
        simple.append(row)
    return np.array(v), ix, np.array(depth,np.int16), np.array(simple,np.int32)

def root_step(a,j):
    b = a.copy()
    b[j] -= a @ C[j]
    return b

roots = orbit(I[0],root_step)[0]
P = np.array(sorted((a for a in roots if np.all(a>=0)),
                    key=lambda a: (int(a.sum()),tuple(a))))
assert len(roots)==240 and len(P)==120
roots = np.concatenate((P,-P))
ri = {a.tobytes():k for k,a in enumerate(roots)}
sr = np.array([ri[a.tobytes()] for a in I])
RT = np.array([[ri[b.tobytes()] for b in roots-((roots@C@a)[:,None])*a]
               for a in P],np.int16)
assert np.all(np.sum(P*(P@C),axis=1)==2)

def weight_orbit(j):
    V,ix,d,S = orbit(I[j],lambda a,i:a-a[i]*C[i])
    R = np.array([[ix[b.tobytes()] for b in V-(V@a)[:,None]*(a@C)]
                  for a in P],np.int32).T.copy()
    assert np.array_equal(S,R[:,sr])
    # All reflection steps of quotient rank loss one are precisely the lower covers.
    D = np.eye(len(V),dtype=bool)
    for k in range(len(V)):
        pred = R[k,d[R[k]]==d[k]-1]
        if len(pred):
            D[k] |= D[pred].any(axis=0)
    return V,S,R,D

A,SA,RA,DA = weight_orbit(0)
B,SB,RB,DB = weight_orbit(7)
assert (len(A),len(B))==(2160,240)

K = len(B)
seen = np.zeros(len(A)*K,bool)
layers = [np.array([0],np.int32)]
seen[0] = True
while True:
    c = layers[-1]
    e = np.unique(SA[c//K]*K+SB[c%K])
    e = e[~seen[e]]
    if not len(e): break
    layers.append(e)
    seen[e] = True
flat = np.concatenate(layers)
N = len(flat)
rank = np.repeat(np.arange(len(layers),dtype=np.int16),[len(c) for c in layers])
starts = np.r_[0,np.cumsum([len(c) for c in layers])]
ia,ib = flat//K,flat%K
index = np.full(len(seen),-1,np.int32)
index[flat] = np.arange(N)
S = index[SA[ia]*K+SB[ib]]
R = index[RA[ia]*K+RB[ib]]
assert N==30240 and rank[-1]==90 and R.min()==0
assert np.all((R==np.arange(N)[:,None]).sum(1)==30)

# Canonical reduced expression by the least possible first letter.
first = (rank[S]<rank[:,None]).argmax(1)
parent = S[np.arange(N),first]
img = np.empty((N,8),np.int16)  # p(alpha_j), signed root index
img[0] = sr
for l,h in zip(starts[1:-1],starts[2:]):
    img[l:h] = RT[sr[first[l:h,None]],img[parent[l:h]]]
assert (img[:,1:7]<120).all()

def word(k):
    out = []
    while k:
        out.append(int(first[k])+1)
        k = parent[k]
    return tuple(out)

def digits(seq):
    return ''.join(map(str,seq))

tops = []
for k in np.flatnonzero((rank>=8)&(rank<=18)&(img[:,0]>=120)&(img[:,7]>=120)):
    a = word(k)
    if len(set(a))==8:
        tops.append((len(a),a,k))
tops.sort()
assert len(tops)>=24
tops = tops[:24]

dr = rank[R] - rank[:,None]
pred = np.where(dr==-1,R,np.int32(N))
# t*x is maximal iff t*p sends each alpha_j, j in J, to a positive root.
actual_up = dr<0
for j in range(1,7):
    actual_up &= RT[:,img[:,j]].T < 120
assert np.all(actual_up[dr==-1])
up_cover = actual_up & (dr==-1)

def bits(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

# Intersect two strict projection downsets when seeking independent displacements.
strictA = [bits(DA[i,ia] & (ia!=i)) for i in range(len(A))]
strictB = [bits(DB[i,ib] & (ib!=i)) for i in range(len(B))]

def independent_witness(x,posbits):
    b = strictA[ia[x]] & strictB[ib[x]] & posbits
    while b:
        h = b.bit_length()-1
        a1 = A[ia[h]]-A[ia[x]]
        a8 = B[ib[h]]-B[ib[x]]
        i = int(np.flatnonzero(a1)[0])
        if np.any(a1[i]*a8 != a8[i]*a1):
            return h
        b ^= 1<<h
    return -1

def embed(small,big):
    positions = []
    for k,i in enumerate(word(big),1):
        v = S[small,i-1]
        if rank[v]<rank[small]:
            positions.append(k)
            small = v
    assert small==0
    return positions

def example(u,x,z,deg,admit):
    neigh = np.flatnonzero(actual_up[x]&admit[R[x]])
    a,b = A[ia[z]]-A[ia[x]],B[ib[z]]-B[ib[x]]
    minor = next(((i+1,j+1,int(a[i]*b[j]-a[j]*b[i]))
                  for i in range(8) for j in range(i+1,8) if a[i]*b[j]!=a[j]*b[i]),None)
    return dict(words_u_p_h=[digits(word(v)) for v in (u,x,z)],
                lengths_w_x_z=[120-int(rank[v]) for v in (u,x,z)],
                degrees_x_z=[int(deg[v]) for v in (x,z)],
                subword_u_in_h=embed(u,z),subword_h_in_p=embed(z,x),
                displacement_minor=minor,
                all_up_maximal_root_length_degree=[
                    (digits(P[r]),120-int(rank[R[x,r]]),int(deg[R[x,r]])) for r in neigh])

hist = Counter()
allhist = Counter()
tot = Counter()
best = None
best_key = None
bad = None
print("Per top: u, length(w), admitted, only-bound-1, only-bound-8, neutral, "
      "eligible, independent, min-detectors-independent",flush=True)
for _,uw,u in tops:
    ba,bb = DA[ia,ia[u]],DB[ib,ib[u]]
    admit = ba&bb
    L = 120-int(rank[u])
    deg = admit[R].sum(1)
    assert deg[admit].min()==L and deg[u]==L
    pos = admit & (deg>L)
    neutral = admit & (deg==L)
    reach = np.zeros(N+1,np.uint8)
    reach[:N] = pos.astype(np.uint8)*2
    reach[u] |= 1
    for l,h in zip(starts[1:-1],starts[2:]):
        reach[l:h] |= np.bitwise_or.reduce(reach[pred[l:h]],axis=1)
    assert np.array_equal((reach[:N]&1)!=0,admit)
    eligible = np.flatnonzero(neutral & ((reach[:N]&2)!=0))
    det = actual_up[eligible] & pos[R[eligible]]
    counts = det.sum(1)
    covercounts = (up_cover[eligible]&det).sum(1)
    pb = bits(pos)
    local = Counter()
    for x,n,nc in zip(eligible,counts,covercounts):
        n = int(n)
        allhist[n] += 1
        z = independent_witness(x,pb)
        if n==0 and bad is None:
            if z<0:
                zz = np.flatnonzero(pos & DA[ia[x],ia] & DB[ib[x],ib])[0]
            else:
                zz = z
            bad = example(u,x,zz,deg,admit)
            print("COUNTEREXAMPLE",bad,flush=True)
        if z<0: continue
        local[n] += 1
        hist[n] += 1
        tot["independent_without_cover"] += int(nc==0)
        key = (n,int(rank[x]-rank[u]),int(rank[x]-rank[z]))
        if best_key is None or key<best_key:
            best_key = key
            best = example(u,x,z,deg,admit)
    onlya,onlyb = int((ba&~bb).sum()),int((bb&~ba).sum())
    for k,v in dict(admitted=admit.sum(),neutral=neutral.sum(),positive=pos.sum(),
                    eligible=len(eligible),independent=sum(local.values()),
                    both_bounds_essential=(onlya>0 and onlyb>0),
                    eligible_without_cover=(covercounts==0).sum()).items():
        tot[k] += int(v)
    print(digits(uw),L,int(admit.sum()),onlya,onlyb,int(neutral.sum()),
          len(eligible),sum(local.values()),min(local,default=None),flush=True)

print("TOTAL",dict(tot))
print("detector multiplicities, all eligible:",sorted(allhist.items()))
print("detector multiplicities, independent witness:",sorted(hist.items()))
print("minimum example; words mean w=w0*u, x=w0*p, z=w0*h:",best)
print("counterexample:",bad)
```
