```python
from array import array
from functools import cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack

start_time = monotonic()
n = 13
ch = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
cb = {p:1<<k for k,p in enumerate(ch)}
ear = [cb[tuple(sorted(((i-1)%n,(i+1)%n)))] for i in range(n)]
@cache
def triang(i,j):
    if j-i <= 1:
        return (0,)
    return tuple(a|b|cb.get((i,k),0)|cb.get((k,j),0)
                 for k in range(i+1,j) for a in triang(i,k) for b in triang(k,j))

def em(t):
    return sum(1<<j for j,b in enumerate(ear) if t&b)
T = sorted(triang(0,12),key=em)
L = len(T)
assert L == len(set(T)) == 58786 and all(t.bit_count()==10 for t in T)
E = np.array(list(map(em,T)),dtype=np.uint16)
def toint(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def unpack(x):
    return np.unpackbits(np.frombuffer(x.to_bytes((L+7)//8,"little"),np.uint8),
                         bitorder="little",count=L)
inc = [toint(np.fromiter((bool(t&(1<<k)) for t in T),np.uint8,L))
       for k in range(len(ch))]
ds = (3,4,5,6)
common = {d:{} for d in ds}
full = (1<<L)-1
for t,e in zip(T,E.tolist()):
    u, met = t,0
    while u:
        b = u & -u
        met |= inc[b.bit_length()-1]
        u ^= b
    for d in ds:
        if not t&cb[0,d]:
            c = common[d]
            c[e] = c.get(e,full) & met

def test(d, seconds):
    end = min(start_time+275,monotonic()+seconds)
    si = np.fromiter((bool(t&cb[0,d]) for t in T),bool,L)
    m,st,w = np.unique(E[~si],return_index=True,return_counts=True)
    A = np.stack([unpack(common[d][int(e)]) for e in m])
    O = np.minimum.reduceat(A[:,~si],st,axis=1).astype(bool)
    S = A[:,si].astype(bool)
    del A
    se = E[si]
    sig = np.column_stack((np.packbits(S.T,axis=1,bitorder="little"),
                           se.astype(np.uint8),(se>>8).astype(np.uint8)))
    _,rep,h = np.unique(sig,axis=0,return_index=True,return_counts=True)
    P = S[:,rep].T.copy()
    pm = se[rep]
    G = ~np.block([[O,P.T],[P,np.ones((len(h),len(h)),bool)]])
    assert np.array_equal(G,G.T) and not G.diagonal().any()
    mask = list(map(int,np.r_[m,pm]))
    weight = np.r_[w,h].astype(np.int64)
    v = len(weight)
    def reflect(e):
        return sum(1<<((d-i)%13) for i in range(13) if e>>i&1)
    lookup = {int(e):i for i,e in enumerate(m)}
    ro = np.array([lookup[reflect(int(e))] for e in m],dtype=int)
    lookup = {(int(e),p.tobytes()):i+len(m) for i,(p,e) in enumerate(zip(P,pm))}
    rr = np.r_[ro,[lookup[reflect(int(e)),p[ro].tobytes()] for p,e in zip(P,pm)]]
    assert np.array_equal(rr[rr],np.arange(v)) and np.array_equal(weight,weight[rr])
    assert np.array_equal(G,G[np.ix_(rr,rr)])
    _,fold = np.unique(np.minimum(rr,np.arange(v)),return_inverse=True)
    f = int(fold.max())+1
    fw = np.zeros(f,dtype=np.int64)
    np.add.at(fw,fold,weight)
    def bset(xs):
        return sum(1<<int(i) for i in xs)
    adj = [bset(np.flatnonzero(row)) for row in G]
    at = [bset(i for i,s in enumerate(mask) if s>>j&1) for j in range(13)]
    exact = [0]*8192
    for i,s in enumerate(mask):
        exact[s] |= 1<<i
    D = array('H')
    path = []
    def walk(left,ok):
        if left.bit_count()<=3:
            q = ok & exact[left]
            while q:
                b = q & -q
                q -= b
                D.extend(path+[b.bit_length()-1]+[v]*(5-len(path)))
            return
        q = ok & at[(left&-left).bit_length()-1]
        while q:
            b = q & -q
            q -= b
            i = b.bit_length()-1
            r = left ^ mask[i]
            if not r:
                D.extend(path+[i]+[v]*(5-len(path)))
            elif r.bit_count()>=2:
                path.append(i)
                walk(r,ok&adj[i])
                path.pop()
    walk(8191,(1<<v)-1)
    C = np.frombuffer(D,dtype=np.uint16).reshape(-1,6)
    H = np.r_[fold,f].astype(np.uint16)[C]
    count = len(C)
    freq = np.bincount(H.ravel(),minlength=f+1)[:f]
    print("d",d,"Q",int(si.sum()),"vertices",v,"folded",f,"partition cliques",count,
          "uncovered folded vertices",int((freq==0).sum()),flush=True)
    rng = np.random.default_rng(413+d)
    perm = rng.permutation(count)
    used = np.zeros(count,bool)
    used[perm[:2400]] = True
    for j in range(6):
        ix = perm[np.argsort(H[perm,j],kind="stable")]
        vals = H[ix,j]
        starts = np.flatnonzero(np.r_[True,vals[1:]!=vals[:-1]])
        for s,t in zip(starts,np.r_[starts[1:],count]):
            if vals[s]!=f:
                used[ix[s:min(s+3,t)]] = True
    ids = np.flatnonzero(used)
    for it in range(50):
        if monotonic()>end-3:
            print("budget reached",d,flush=True)
            return
        sub = H[ids]
        ci,sj = np.nonzero(sub!=f)
        A = coo_matrix((np.ones(len(ci)),(sub[ci,sj],ci)),shape=(f,len(ids))).tocsc()
        B = hstack([A,eye(f,format="csc")],format="csc")
        sol = linprog(np.ones(B.shape[1]),A_ub=-B,b_ub=-fw,bounds=(0,None),
                      method="highs-ipm",options={"time_limit":max(1,end-monotonic()-2)})
        if not sol.success:
            print("LP stopped",d,sol.message,flush=True)
            return
        den = 1<<24
        mult = np.ceil(np.maximum(0,sol.x[:len(ids)])*den).astype(np.int64)
        # Each folded column is the average of a clique and its reflection.
        # Verify the bound on original, unfolded vertices using integers.
        hit = np.zeros(v,dtype=np.int64)
        nz = np.flatnonzero(mult)
        for k in nz:
            row = C[ids[k]]
            u = row[row!=v].astype(int)
            assert G[np.ix_(u,u)].sum()==len(u)*(len(u)-1)
            np.add.at(hit,u,mult[k])
            np.add.at(hit,rr[u],mult[k])
        deficit = np.maximum(0,2*den*weight-hit)
        numerator = 2*int(mult.sum())+int(deficit.sum())
        assert np.all(hit+deficit>=2*den*weight)
        upper = numerator//(2*den)
        print("d",d,"iteration",it,"columns",len(ids),"integer upper",upper,
              "elapsed",round(monotonic()-start_time,1),flush=True)
        if upper<=16796:
            assert upper==16796
            print("EXACT OPTIMUM",d,16796,"cover",numerator,2*den,
                  "nonzero reflected clique pairs",len(nz),
                  "singleton repairs",np.count_nonzero(deficit),flush=True)
            return
        y = np.r_[-sol.ineqlin.marginals,0.]
        price = sum(y[H[:,j]] for j in range(6))
        ix = np.flatnonzero((~used)&(price>1+1e-8))
        if not len(ix):
            print("partition relaxation exhausted",d,sol.fun,flush=True)
            return
        k = min(350,len(ix))
        top = ix[np.argpartition(-price[ix],k-1)[:k]]
        extra = rng.choice(ix,size=min(650,len(ix)),replace=False)
        new = np.unique(np.r_[top,extra])
        used[new] = True
        ids = np.r_[ids,new]

for d in ds:
    if monotonic()<start_time+250:
        test(d,95 if d==3 else 65)
```
