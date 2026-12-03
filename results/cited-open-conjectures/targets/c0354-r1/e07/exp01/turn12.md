```python
from math import comb
from fractions import Fraction
from functools import cache
from itertools import product
from collections import Counter, defaultdict, deque
from time import monotonic
import numpy as np
from scipy.optimize import linprog

P = 2470802868028531
start = monotonic()

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def tail(n,k,s,h):
    return sum(C(k,j)*C(n-k,s-j) for j in range(h,k+1))

def volume(side,k,h,a,b):
    if side==0:
        return tail(30,k,a,h)*C(32,b)
    return C(30,a)*tail(32,k,b,h)

pr = [(X,Y) for X in range(21,31) for Y in range(11)]
def model(r,d,s,k):
    x = max(21,r-10)-d
    y = r-x
    a,b = 30-x,y
    h = k//2+d
    if not (0<=a<=30 and 0<=b<=32) or not volume(s,k,h,a,b):
        return
    layers = []
    for z in range(d):
        if min(a,b)<z:
            continue
        M = volume(s,k,h-z,a-z,b-z)
        K = tuple(volume(s,k,h-z,X,32-Y) if max(42-x-X,y+Y-20)>z else 0
                  for X,Y in pr)
        layers.append((M,K))
    if len(layers)==1:
        m,k0 = layers[0]
        q = Fraction(m,sum(k0))
    else:
        (m,k0),(n,k1) = layers
        rays = {(1,0),(0,1)} | {(b,a) for a,b in zip(k0,k1) if a and b}
        q = max(Fraction(i*m+j*n,sum(max(i*l,j*v) for l,v in zip(k0,k1)))
                for i,j in rays)
    return q,tuple(layers)

models = {}
for r,d,s in product(range(63),(1,2),(0,1)):
    for k in range(2,(30,32)[s]+1,2):
        m = model(r,d,s,k)
        if m:
            models[r,d,s,k] = m
order = sorted(models,key=lambda g:(-models[g][0],g))
q = [models[g][0] for g in order]
n = len(q)

@cache
def marginal_paid(layers):
    M,K = zip(*layers)
    p = len(M)
    D = np.array(K,dtype=float)/np.array(M,dtype=float)[:,None]
    I,J = np.nonzero(D)
    used,jj = np.unique(J,return_inverse=True)
    N = len(I)
    A = np.zeros((p+len(used),N+1))
    A[:p,-1] = 1
    A[I,np.arange(N)] = -D[I,J]
    A[p+jj,np.arange(N)] = 1
    c = np.zeros(N+1)
    c[-1] = -1
    sol = linprog(c,A_ub=A,b_ub=[0]*p+[1]*len(used),bounds=(0,None),method="highs")
    assert sol.success
    den = 10**10
    alloc = [max(0,round(float(x)*den)) for x in sol.x[:-1]]
    for j in range(len(used)):
        es = np.flatnonzero(jj==j).tolist()
        extra = sum(alloc[e] for e in es)-den
        if extra>0:
            alloc[max(es,key=alloc.__getitem__)] -= extra
        assert min(alloc[e] for e in es)>=0 and sum(alloc[e] for e in es)<=den
    paid = [0]*p
    for v,i,j in zip(alloc,I,J):
        paid[i] += v*K[i][j]
    return all(a>=den*m for a,m in zip(paid,M))

# Record the exact block-binomial multiplicities of arm paths. Checkpoints
# are measured outward from cut 30; the arm bits are left zeros/right ones.
@cache
def arm(n,ks,s):
    if not 0<=s<=n:
        return ()
    out = []
    def visit(j,h,tup,w):
        k = ks[j-1] if j else 0
        if j==len(ks):
            v = C(n-k,s-h)
            if v:
                out.append((tup,w*v))
            return
        L = ks[j]-k
        for t in range(max(0,s-h-(n-ks[j])),min(L,s-h)+1):
            visit(j+1,h+t,tup+(h+t,),w*C(L,t))
    visit(0,0,(),1)
    assert sum(w for _,w in out)==C(n,s)
    return tuple(out)

@cache
def product_profiles(lk,rk):
    L,R = Counter(),Counter()
    for a in range(10):
        for h,w in arm(30,lk,a):
            L[min(2,9-a),h] += w
    for b in range(11):
        for h,w in arm(32,rk,b):
            R[min(2,10-b),h] += w
    p = [(u,v,h+k,w*t) for (u,h),w in L.items() for (v,k),t in R.items()]
    assert sum(x[-1] for x in p)==P
    return (np.array([a for a,b,h,w in p],np.int16),
            np.array([b for a,b,h,w in p],np.int16),
            np.array([h for a,b,h,w in p],np.int16),
            np.array([w for a,b,h,w in p],np.int64))

def compress(rows,w):
    keys,inv = np.unique(np.packbits(rows,axis=1),axis=0,return_inverse=True)
    weight = np.zeros(len(keys),np.int64)
    np.add.at(weight,inv.ravel(),w)
    return np.unpackbits(keys,axis=1,count=rows.shape[1]).astype(bool),weight

def maxflow(F,w,v):
    n,m = F.shape
    src,dst = n+m,n+m+1
    adj = [[] for _ in range(dst+1)]
    to,res = [],[]
    def edge(i,j,t):
        e = len(to)
        adj[i].append(e)
        adj[j].append(e+1)
        to.extend((j,i))
        res.extend((t,0))
    W = int(w.sum())
    for i,x in enumerate(w):
        edge(src,i,int(x))
        for j in np.flatnonzero(F[i]):
            edge(i,n+int(j),W+1)
    for j,x in enumerate(v):
        edge(n+j,dst,int(x))
    value = 0
    while value<W:
        level = [-1]*len(adj)
        level[src] = 0
        queue = deque([src])
        while queue:
            i = queue.popleft()
            if 0<=level[dst]<=level[i]:
                continue
            for e in adj[i]:
                j = to[e]
                if res[e] and level[j]<0:
                    level[j]=level[i]+1
                    queue.append(j)
        if level[dst]<0:
            break
        ptr = [0]*len(adj)
        def send(i,v):
            if i==dst:
                return v
            while ptr[i]<len(adj[i]):
                e = adj[i][ptr[i]]
                j = to[e]
                if res[e] and level[i]+1==level[j]:
                    f = send(j,min(v,res[e]))
                    if f:
                        res[e]-=f
                        res[e^1]+=f
                        return f
                ptr[i]+=1
            return 0
        while value<W and (f:=send(src,W-value)):
            value+=f
    return W,value

def joint(gs):
    lk,rk = [tuple(sorted({k for r,d,s,k in gs if s==side})) for side in (0,1)]
    heights = lk+rk
    # In a seed's cone, an actual outsider with remaining miss e has
    # moved d-e ones across the split. Its witness-arm count at k is
    # therefore >= k/2+e. Take the UNION when several seeds allow it.
    allowed = defaultdict(set)
    for r,d,s,k in gs:
        j = lk.index(k) if s==0 else len(lk)+rk.index(k)
        for e in range(1,d+1):
            allowed[r,e].add((j,k//2+e))
    out = []
    for (r,e),checks in allowed.items():
        x = max(21,r-10)-e
        y = r-x
        for (h,w),(k,t) in product(arm(30,lk,30-x),arm(32,rk,y)):
            path = h+k
            if any(path[j]>=quota for j,quota in checks):
                out.append((x-21,10-y,path,w*t))
    U,V,J,pw = product_profiles(lk,rk)
    u = np.array([a for a,b,h,w in out],np.int16)
    v = np.array([b for a,b,h,w in out],np.int16)
    H = np.array([h for a,b,h,w in out],np.int16)
    w = np.array([w for a,b,h,w in out],np.int64)
    t = -np.minimum(u[:,None]+U,v[:,None]+V)
    F = t>0
    for j,k in enumerate(heights):
        F &= H[:,None,j]+J[:,j]-k<t

    # For every true entry (i,j), nest the outsider's arm bits and the
    # complement of the product's arm bits using a shared random
    # permutation in each interval. Both marginals are uniform. The
    # prefix excess is monotone within each interval and fails at both
    # endpoints, so it fails at EVERY cut under this coupling. Therefore
    # the deleted fraction of j is >= the selected fraction of i.
    # Joining identical signatures preserves these fractional constraints.
    useful = F.any(axis=0)
    T,v = compress(F[:,useful].T,pw[useful])
    F,w = compress(T.T,w)
    W,flow = maxflow(F,w,v)
    return W,flow,F.shape,int(F.sum())

hard = []
counts = Counter()
for i in range(n-2):
    if sum(q[i:i+3])<=1:
        break
    for j in range(i+1,n-1):
        if q[i]+q[j]+q[j+1]<=1:
            break
        for k in range(j+1,n):
            if q[i]+q[j]+q[k]<=1:
                break
            gs = tuple(order[a] for a in (i,j,k))
            rs = {g[0] for g in gs}
            counts["sum>1"]+=1
            if (len(rs)==1 and 29<=min(rs)<=33) or (rs<={31,32} and all(g[1]==1 for g in gs)):
                counts["previous rank bounds"]+=1
            elif marginal_paid(tuple(sorted(l for g in gs for l in models[g][1]))):
                counts["marginal allocation"]+=1
            else:
                hard.append(gs)

print("classes, distinct triples, counts, needing new test:",
      n,comb(n,3),dict(counts),len(hard),flush=True)
unclosed = []
certs = []
for gs in hard:
    if monotonic()-start>235:
        break
    W,flow,shape,edges = joint(gs)
    if flow<W:
        unclosed.append((gs,W,flow,W-flow))
    else:
        certs.append((W,gs,shape,edges))
print("new exact joint certificates",len(certs),"remaining positive relaxations",
      len(unclosed),"not run",len(hard)-len(certs)-len(unclosed),
      "largest saturated demand",max(certs,default=None),
      "elapsed",round(monotonic()-start,2))
print("remaining (classes,total possible additions,flow,net upper bound):",unclosed)
```
