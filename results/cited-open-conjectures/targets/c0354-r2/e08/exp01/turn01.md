```python
from math import comb
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def H(a):
    return sum(comb(a, k) for k in range(a // 2 + 1, a + 1))

products = [(H(a)*H(b)*2**(30-a-b), a, b)
            for a in range(2, 29, 2) for b in range(2, 31-a, 2)]
M = max(z[0] for z in products)
print("product maximum and maximizing ordered supports:",
      M, [(a,b) for w,a,b in products if w == M], flush=True)

def compositions(d):
    return [(a,b,c,d-a-b-c) for a in range(d+1)
            for b in range(d-a+1) for c in range(d-a-b+1)]

# Exhaustive integer transportation DP. Remove one fixed row item and
# minimize over all four possible column items matched to it.
T = [np.zeros((1,1), dtype=np.int16)]
U = [compositions(0)]
cost = [[(a & b).bit_count() for b in range(4)] for a in range(4)]
for d in range(1,15):
    u = compositions(d)
    old = {z:i for i,z in enumerate(U[-1])}
    child = np.full((len(u),4), -1, dtype=int)
    for k,z in enumerate(u):
        for a in range(4):
            if z[a]:
                y = list(z)
                y[a] -= 1
                child[k,a] = old[tuple(y)]
    A = np.full((len(u),len(u)), 100, dtype=np.int16)
    for k,z in enumerate(u):
        a = next(a for a in range(4) if z[a])
        prev = T[-1][child[k,a]]
        for b in range(4):
            ok = child[:,b] >= 0
            A[k,ok] = np.minimum(A[k,ok], prev[child[ok,b]] + cost[a][b])
    # Independently check the closed form used to justify orientation.
    a,b,c,e = np.array(u, dtype=np.int16).T
    h, t, s = e-a, c-b, b+c
    hh = h[:,None]+h
    D = np.maximum.reduce((abs(hh), abs(t[:,None]+t), abs(s[:,None]-s)))
    assert np.array_equal(2*A, hh+D)
    U.append(u)
    T.append(A)
print("ordered trace-pair transportation minima verified:",
      sum(x.size for x in T), flush=True)

def instance(d):
    u, A = U[d], T[d]
    pos = {z:k for k,z in enumerate(u)}
    L, R = 14-d, 16-d
    z = []
    for k,(a,b,c,e) in enumerate(u):
        mirror = pos[a,c,b,e]
        mult = comb(d,a)*comb(d-a,b)*comb(d-a-b,c)
        for i in range(L+1):
            for j in range(R+1):
                rank = b+c+2*e+i+j
                extra = max(0,2*i-L)+max(0,2*j-R)
                I = int(A[k,k])+extra
                if min(I,30-2*rank+I) < 2:
                    continue
                # Swapping the two matched axes negates t=c-b only.
                # Orient every singly chosen mirror pair toward t>=0.
                # By the verified formula this improves singly/singly
                # minima; a doubly chosen pair already tests both signs.
                if c < b:
                    I = int(A[k,mirror])+extra
                    if min(I,30-2*rank+I) < 2:
                        continue
                z.append((k,mirror,i,j,rank,c-b,
                          mult*comb(L,i)*comb(R,j),c+e+i,b+e+j))
    k,m,i,j,r,t,w,x,y = np.array(z, dtype=np.int64).T
    P = (x >= 8) & (y <= 7)
    assert w[P].sum() == M
    def minima(v, ids, oriented=True):
        # If either profile has negative t, its mirror must also be
        # retained. Opposite signs give the worse of the two alignments.
        flip = ((t[v]<0)|(t[ids]<0)) & (t[v]*t[ids]>0) if oriented else False
        kk = np.where(flip,m[ids],k[ids])
        I = A[k[v],kk]+np.maximum(0,i[v]+i[ids]-L)+np.maximum(0,j[v]+j[ids]-R)
        return I, 30-r[v]-r[ids]+I
    return z,w,P,minima

def root_test(d):
    z,w,P,mins = instance(d)
    pin, out = np.flatnonzero(P), np.flatnonzero(~P)
    loI = loZ = 30
    for v in pin:
        I,Z = mins(v,pin,False)
        loI,loZ = min(loI,int(I.min())),min(loZ,int(Z.min()))
    assert (loI,loZ) == (2,2)
    conflicts = []
    for v in out:
        I,Z = mins(v,pin)
        conflicts.append(np.flatnonzero((I<2)|(Z<2)).astype(np.int32))
    ne = sum(map(len,conflicts))
    supply = int(w[out].sum())
    base = (d, len(U[d])*(15-d)*(17-d), len(w), len(pin), supply, ne)
    if ne > 900000:
        print("d,total,oriented survivors,product profiles,supply,arcs:",
              base, "flow skipped (memory cap)", flush=True)
        return
    # In a valid selection, each chosen outside profile excludes every
    # conflicting product profile. A saturated flow charges all its
    # weight to distinct excluded product weight units.
    no,ni = len(out),len(pin)
    src,sink = no+ni,no+ni+1
    row = np.r_[np.full(no,src),np.repeat(np.arange(no),list(map(len,conflicts))),
                no+np.arange(ni)]
    col = np.r_[np.arange(no),no+np.concatenate(conflicts),np.full(ni,sink)]
    cap = np.r_[w[out],np.full(ne,M+1),w[pin]]
    G = coo_matrix((cap,(row,col)),shape=(sink+1,sink+1)).tocsr()
    f = maximum_flow(G,src,sink)
    gap = supply-int(f.flow_value)
    print("d,total,oriented survivors,product profiles,supply,arcs:",base,
          "flow",int(f.flow_value),"exact relaxation UB",M+gap,
          "product minima",(loI,loZ),flush=True)
    if gap:
        resid = G-f.flow
        resid.eliminate_zeros()
        reachable = breadth_first_order(resid,src,directed=True,return_predecessors=False)
        S = out[reachable[reachable<no]]
        lost = pin[reachable[(reachable>=no)&(reachable<src)]-no]
        assert int(w[S].sum()-w[lost].sum()) == gap
        bad = 0
        for h,v in enumerate(S):
            I,Z = mins(v,S[h+1:])
            bad += int(np.count_nonzero((I<2)|(Z<2)))
        print("  min-cut outside profiles / excluded product profiles /",
              "internal outside conflicts:",len(S),len(lost),bad,flush=True)
        if not bad:
            keep = np.r_[S,np.setdiff1d(pin,lost)]
            ai = az = 30
            for v in keep:
                I,Z = mins(v,keep,False)
                ai,az = min(ai,int(I.min())),min(az,int(Z.min()))
            assert min(ai,az)>=2 and int(w[keep].sum())>M
            print("WIN",d,int(w[keep].sum()),ai,az,
                  [(*U[d][z[v][0]],z[v][2],z[v][3]) for v in keep],flush=True)

start = monotonic()
for d in (14,13,12,1,2,3,4,5,6,7,8,9,10,11,0):
    root_test(d)
    if monotonic()-start > 225:
        print("batch time budget reached after d =",d,flush=True)
        break
```
