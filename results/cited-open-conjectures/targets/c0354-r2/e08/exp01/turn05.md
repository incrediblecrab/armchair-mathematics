```python
from math import comb
from time import monotonic
import numpy as np

M = 170532508

def profiles(d, orient):
    L, R = 14-d, 16-d
    rows = []
    for a in range(d+1):
        for b in range(d-a+1):
            for c in range(d-a-b+1):
                e = d-a-b-c
                h, t, s = e-a, c-b, b+c
                m = comb(d,a)*comb(d-a,b)*comb(d-a-b,c)
                for i in range(L+1):
                    for j in range(R+1):
                        r = d+h+i+j
                        u = max(t,0) if orient else abs(t)
                        I = h+max(abs(h),u)+max(0,2*i-L)+max(0,2*j-R)
                        if min(I,30-2*r+I) >= 2:
                            rows.append((a,b,c,e,i,j,h,t,s,r,
                                         m*comb(L,i)*comb(R,j)))
    return np.array(rows,dtype=np.int64)

def minima(data, d, k, orient):
    i,j,h,t,s,r = data[:,4:10].T
    H = h[k]+h
    T = abs(t[k]+t)
    if orient:
        T = np.where((t[k]<0)|(t<0),abs(abs(t[k])-abs(t)),T)
    delta = np.maximum(abs(H),T)
    extra = np.maximum(0,i[k]+i-(14-d))+np.maximum(0,j[k]+j-(16-d))
    I0 = (H+delta)//2 + extra
    I = (H+np.maximum(delta,abs(s[k]-s)))//2 + extra
    return I,30-r[k]-r+I,I0,30-r[k]-r+I0

def mechanism(d):
    data = profiles(d,False)
    w = data[:,-1]
    a,b,c,e,i,j = data[:,:6].T
    P = (c+e+i>=8)&(b+e+j<=7)
    by_inside = [0,0,0]
    best = None
    for v in range(len(data)):
        I,Z,I0,Z0 = minima(data,d,v,False)
        ids = np.flatnonzero((np.arange(len(w))>v)&(I>=2)&(Z>=2)&((I0<2)|(Z0<2)))
        q = int(P[v]) + P[ids].astype(int)
        for k in range(3):
            by_inside[k] += int(np.count_nonzero(q==k))
        if len(ids):
            u = int(ids[np.argmax(w[ids])])
            pair = (int(w[v])*int(w[u]),v,u,int(I0[u]),int(Z0[u]),int(I[u]),int(Z[u]))
            if best is None or pair>best:
                best = pair
    print("mechanism d",d,"self-compatible profiles",len(data),
          "newly compatible unordered pairs with 0/1/2 product endpoints",by_inside,
          flush=True)
    if best:
        val,v,u,*vals = best
        print("heaviest newly compatible pair by product of orbit weights:",
              data[v,:6].tolist(),data[u,:6].tolist(),
              "weights",int(w[v]),int(w[u]),"unmatched-block baseline / exact minima",
              vals[:2],vals[2:],flush=True)

def bits(E):
    return [int.from_bytes(row.tobytes(),"little")
            for row in np.packbits(E,axis=1,bitorder="little")]

def indices(S):
    while S:
        b = S&-S
        yield b.bit_length()-1
        S -= b

def experiment(d, budget):
    start = monotonic()
    raw = profiles(d,True)
    a,b,c,e,i,j = raw[:,:6].T
    product = (c+e+i>=8)&(b+e+j<=7)
    assert int(raw[product,-1].sum())==M
    E = np.empty((len(raw),len(raw)),bool)
    for k in range(len(raw)):
        I,Z,_,_ = minima(raw,d,k,True)
        E[k] = (I<2)|(Z<2)
    assert np.array_equal(E,E.T) and not E.diagonal().any()
    assert not E[np.ix_(product,product)].any()
    twins = {}
    for k,mask in enumerate(bits(E)):
        twins.setdefault(mask,[]).append(k)
    groups = sorted(twins.values(),key=lambda g:-int(raw[g,-1].sum()))
    assert all(np.all(product[g]==product[g[0]]) for g in groups)
    reps = np.array([g[0] for g in groups])
    E = E[np.ix_(reps,reps)]
    P = product[reps]
    w = [int(raw[g,-1].sum()) for g in groups]
    n = len(w)
    N = bits(E)
    full = (1<<n)-1
    pm = sum(1<<int(k) for k in np.flatnonzero(P))
    slabs = [sum(1<<i for i,v in enumerate(w) if (v>>k)&1)
             for k in range(max(w).bit_length())]
    def weight(S):
        return sum((S&B).bit_count()<<k for k,B in enumerate(slabs))
    assert weight(pm)==M
    order = np.argsort(E.sum(axis=1),kind="stable")
    desc = []
    for v,row in enumerate(E):
        S = full
        for j in order[row[order]]:
            S &= N[j]
            if S==(1<<v): break
        assert S&(1<<v)
        desc.append(S)

    def cover(C):
        rem = w.copy()
        live = C
        paid = 0
        baseline = weight(C&pm)
        while live:
            cand = live
            clique = []
            while cand:
                v = (cand&-cand).bit_length()-1
                clique.append(v)
                cand &= N[v]
            delta = min(rem[v] for v in clique)
            paid += delta
            for v in clique:
                rem[v] -= delta
                if P[v]: baseline -= delta
                if not rem[v]: live ^= 1<<v
            if paid+baseline>M: return None
        return paid

    nodes = leaves = direct = maxdepth = maxleaf = 0
    frontier = [(full,0)]
    while frontier and monotonic()-start<budget:
        C,depth = frontier.pop()
        nodes += 1
        maxdepth = max(maxdepth,depth)
        val = weight(C)
        if val<=M:
            direct += 1
            maxleaf = max(maxleaf,val)
            continue
        ub = cover(C)
        if ub is not None:
            assert ub<=M
            leaves += 1
            maxleaf = max(maxleaf,ub)
            continue
        pool = list(indices(C))
        step = max(1,len(pool)//95)
        best,pivot = 0,-1
        for v in dict.fromkeys(pool[:90]+pool[(depth%step)::step]):
            blocked = C&N[v]
            if not blocked: continue
            x,y = weight(blocked),weight(C&desc[v])
            score = min(x,y)*(3*max(x,y)+min(x,y))
            if score>best: best,pivot = score,v
        if pivot<0:
            pivot = next((v for v in pool if C&N[v]),-1)
        if pivot<0:
            data = raw[[k for v in pool for k in groups[v]]]
            ai = az = 30
            for k in range(len(data)):
                I,Z,_,_ = minima(data,d,k,False)
                ai,az = min(ai,int(I.min())),min(az,int(Z.min()))
            assert min(ai,az)>=2 and int(data[:,-1].sum())==val>M
            print("WIN",d,val,ai,az,data[:,:6].tolist(),flush=True)
            return "win"
        yes,no = C&~N[pivot],C&~desc[pivot]
        assert yes!=C and no!=C
        for child in sorted((yes,no),key=lambda B:weight(B&pm),reverse=True):
            frontier.append((child,depth+1))
    ub = max([M]+[weight(C) for C,_ in frontier])
    print("OPEN" if frontier else "PROVED",d,
          "raw/oriented/merged",comb(d+3,3)*(15-d)*(17-d),len(raw),n,
          "lower/upper",M,ub,"nodes/direct leaves/cover leaves/depth/largest closed bound",
          nodes,direct,leaves,maxdepth,maxleaf,"pending",len(frontier),
          "seconds",round(monotonic()-start,1),flush=True)
    if not frontier:
        assert nodes==2*(leaves+direct)-1 and maxleaf==M
    return "open" if frontier else "proved"

start = monotonic()
mechanism(14)
for d in (5,6,8,9,11,14,13,12,10,7,4,3,2,1,0):
    remaining = 280-(monotonic()-start)
    if remaining<3:
        print("batch budget reached before d",d,flush=True)
        break
    if experiment(d,min(58,remaining))=="win":
        break
```
