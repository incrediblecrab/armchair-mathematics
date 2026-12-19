```python
from itertools import accumulate, batched
from math import comb
import numpy as np

N = 62
L = np.zeros((N+1, N+2), dtype=np.int64)
K = np.zeros((N+1, N+1), dtype=np.int64)
for m in range(N+1):
    L[m,1:m+2] = list(accumulate(comb(m,k) for k in range(m+1)))
    L[m,m+2:] = 1 << m
    for t in range(2,m+1):
        e = (m-t) % 2
        K[m,t] = int(L[m-e,1+(m-e-t)//2]) << e
B = np.zeros((N+1,N+1,N+1), dtype=np.int64)
for n in range(51,N+1):
    for m in range(n+1):
        np.maximum(B[n], K[m,:,None]*K[n-m,None,:], out=B[n])

def cases(c,e,f):
    for n in range(51,N+1):
        for p in range(2,(n-c-e-f)//2+1):
            q0 = p + (n-c-2*p-e-f) % 2
            for q in range(q0,n-c-p-e-f+1,2):
                slack = n-c-p-q
                hi = min(slack-f, slack//2) if p==q else slack-f
                for k in range(e,hi+1,2):
                    yield (n,p,q,p+k,n-c-p-k)

def solve(batch,c,e,f,trace=False):
    n,p,q,a,b = np.array(batch,dtype=np.intp).T
    A,H = (a-p)[:,None],(b-q)[:,None]
    D = None
    relaxed = np.zeros(len(batch),dtype=np.int64)
    hist = []
    for i in range(c//2,-1,-1):
        d = c-2*i
        U = np.arange(e,d+1,2) if d else np.array([0])
        V = np.arange(f,d+1,2) if d else np.array([0])
        def vol(m,x):
            return L[m[:,None],np.clip(1+x//2,0,N+1)]
        S = vol(a,A-U)[:,:,None] * vol(b,H+V)[:,None,:]
        if d:
            S += vol(a,A+U)[:,:,None] * vol(b,H-V)[:,None,:]
        S *= comb(c,i)
        # Upper bound in the same model: permit inconsistent radii
        # at consecutive reflected pairs, maximizing each pair separately.
        relaxed += S.max(axis=(1,2))
        if D is not None:
            rows,r,s = D.shape
            nr,ns = len(U),len(V)
            P = np.zeros((rows,nr,s),dtype=np.int64)
            for k in range(nr-r+1):
                np.maximum(P[:,k:k+r,:],D,out=P[:,k:k+r,:])
            Q = np.zeros_like(S)
            for k in range(ns-s+1):
                np.maximum(Q[:,:,k:k+s],P,out=Q[:,:,k:k+s])
            S += Q
        D = S
        if trace:
            hist.append((U,V,D[0].copy()))
    if trace:
        return hist
    return D.max(axis=(1,2)), np.maximum(D[:,0,:].max(1),D[:,:,0].max(1)), relaxed

def certificate(row,c,e,f):
    n,p,q,a,b = row
    hist = solve([row],c,e,f,True)
    U,V,D = hist[-1]
    k,l = np.unravel_index(D.argmax(),D.shape)
    u,v = int(U[k]),int(V[l])
    R,T = [0]*(c+1),[0]*(c+1)
    for i in range(c//2+1):
        j = c-i
        R[i],R[j] = a-p-u,a-p+u
        T[i],T[j] = b-q-v,b-q+v
        if i<c//2:
            U,V,P = hist[-2-i]
            _,u,v = max((int(P[k,l]),int(s),int(t))
                        for k,s in enumerate(U) if 0<=u-s<=2
                        for l,t in enumerate(V) if 0<=v-t<=2)
    x = [min(a,r//2) for r in R]
    y = [min(b,s//2) for s in reversed(T)]
    active = [i for i in range(c+1) if min(x[i],y[i])>=0]
    def ball(m,r):
        return sum(comb(m,k) for k in range(r+1))
    size = sum(comb(c,i)*ball(a,x[i])*ball(b,y[i]) for i in active)
    mi = min(max(0,a-x[i]-x[j])+max(0,i+j-c) for i in active for j in active)
    mo = min(max(0,b-y[i]-y[j])+max(0,c-i-j) for i in active for j in active)
    def kat(m,t):
        parity = (m-t)%2
        return ball(m-parity,(m-parity-t)//2) << parity
    splits = [(kat(m,p)*kat(n-m,q),m) for m in range(p,n-q+1)]
    z = max(s for s,m in splits)
    assert size==int(D.max()) and mi>=p and mo>=q and size>z
    return dict(n=n,p=p,q=q,a=a,c=c,b=b,twice_R=R,twice_T=T,size=size,
                min_intersection=mi,min_common_omission=mo,product=z,
                best_split_sizes=[m for s,m in splits if s==z])

def run():
    counts = np.zeros(7,dtype=np.int64)
    by_n = np.zeros(N+1,dtype=np.int64)
    first_relaxed_win = first_joint_gain = None
    for c in range(1,N-3):
        for e in range(2):
            for f in range(2):
                for batch in batched(cases(c,e,f),min(768,220000//(1+c//2)**2)):
                    n,p,q,a,b = np.array(batch,dtype=np.intp).T
                    s,one,u = solve(batch,c,e,f)
                    z = B[n,p,q]
                    end = np.maximum(K[a,p]*K[b+c,q],K[a+c,p]*K[b,q])
                    if np.any(s>z):
                        k = int(np.flatnonzero(s>z)[0])
                        print("WIN",certificate(batch[k],c,e,f),flush=True)
                        return
                    assert np.all(one<=s) and np.all(s<=u)
                    counts += [len(batch),np.sum(s==z),np.sum(s>end),np.sum(s>one),
                               np.sum(u>end),np.sum(u>z),np.sum(u==s)]
                    by_n += np.bincount(n,minlength=N+1)
                    for mask,is_relaxed in ((u>z,True),(s>one,False)):
                        ix = np.flatnonzero(mask)
                        if ix.size:
                            k = int(ix[0])
                            item = (batch[k],c,int(s[k]),int(one[k]),int(end[k]),
                                    int(z[k]),int(u[k]))
                            if is_relaxed:
                                if first_relaxed_win is None or item<first_relaxed_win:
                                    first_relaxed_win=item
                            elif first_joint_gain is None or item<first_joint_gain:
                                first_joint_gain=item
        if c in (5,10,20,30,40,50,58):
            print("through c",c,"counts",counts.tolist(),flush=True)
    for n in range(51,N+1):
        assert by_n[n] == (comb(n-1,4)+comb((n-1)//2,2))//2
    print("counts = tested, tie product, beat endpoints, require both beyond parity minimum,"
          " relaxed beats endpoints, relaxed beats product, relaxed equals DP")
    print(counts.tolist())
    print("cases by n=51..62:",by_n[51:].tolist())
    print("records: ((n,p,q,a,b),c,DP,one_minimal,endpoint,product,relaxed)")
    print("first relaxed win:",first_relaxed_win)
    print("first requiring both beyond parity minimum:",first_joint_gain)

run()
```
