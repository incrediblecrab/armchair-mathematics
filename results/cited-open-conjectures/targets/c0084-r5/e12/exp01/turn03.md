```python
from collections import Counter
import numpy as np

def e8_exchange():
    n = 8
    A = 2*np.eye(n, dtype=np.int16)
    for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
        A[i-1,j-1] = A[j-1,i-1] = -1
    eye = np.eye(n, dtype=np.int16)
    def sr(i,r):
        b = r.copy()
        b[i] -= A[i] @ r
        return b
    simple = [tuple(row) for row in eye]
    seen = set(simple)
    queue = list(simple)
    for root in queue:
        for i in range(n):
            t = tuple(sr(i,np.array(root)))
            if t not in seen:
                queue.append(t)
                seen.add(t)
    roots = sorted((r for r in seen if min(r)>=0),key=lambda r:(sum(r),r))
    assert len(roots)==120
    rid = {r:i for i,r in enumerate(roots)}
    R = np.array(roots,dtype=np.int16)
    si = [rid[s] for s in simple]
    pred = {}
    for ti,r in enumerate(R):
        if ti not in si:
            i = int(np.flatnonzero(A@r>0)[0])
            p = rid[tuple(sr(i,r))]
            assert p<ti
            pred[ti]=(i,p)

    def scan(complement,all_tops):
        J = [i for i in range(n) if i+1 not in complement]
        h = np.array([int(i not in J) for i in range(n)],dtype=np.int16)
        B = eye.copy()
        parlen = 0
        while True:
            i = next((i for i in J if B[:,i].min()>=0),None)
            if i is None: break
            B -= B[:,i:i+1]*A[i]
            parlen += 1
        assert np.all(B[:,J]<=0)
        weights = [tuple(h)]
        idx = {weights[0]:0}
        parent = [-1]; last = [-1]; depth = [0]
        for k,wt in enumerate(weights):
            v = np.array(wt)
            for i in np.flatnonzero(v>0):
                t = tuple(v-v[i]*A[i])
                if t not in idx:
                    idx[t]=len(weights); weights.append(t)
                    parent.append(k); last.append(int(i)); depth.append(depth[k]+1)
        V = np.array(weights,dtype=np.int16)
        N = len(V)
        assert N == (2160 if all_tops else 30240)
        S = np.array([[idx[tuple(t)] for t in V-V[:,i:i+1]*A[i]] for i in range(n)],dtype=np.int32)
        M = np.empty((len(R),N),dtype=np.int32)
        for i,s in enumerate(si): M[s] = S[i]
        for ti,(i,p) in pred.items(): M[ti] = S[i,M[p,S[i]]]
        up = (V@R.T)>0
        gamma = np.empty((N,n,len(J)),dtype=np.int16)
        gamma[0] = -B[:,J]
        for k in range(1,N):
            p,i = parent[k],last[k]
            gamma[k]=gamma[p]
            gamma[k,i]-= A[i]@gamma[p]
        assert gamma.min()>=0
        stable = np.zeros(N,dtype=bool); stable[0]=1
        if all_tops:
            ideals = np.zeros((N,N),dtype=bool)
            ideals[0]=stable
            for k in range(1,N):
                prev=ideals[parent[k]]
                ideals[k]=prev|prev[S[last[k]]]
            tops=range(N)
        else:
            v=h.copy()
            for i in (7,0): v-=v[i]*A[i]
            top=idx[tuple(-v)]
            assert depth[top]+parlen==118
            path=[]; k=top
            while k:
                path.append(last[k]); k=parent[k]
            for i in reversed(path): stable |= stable[S[i]]
            ideals={top:stable}; tops=[top]
        stats=Counter(); defects=Counter(); eligible_hist=Counter()
        cache={}; exceptions={}
        for top in tops:
            I=ideals[top]; L=depth[top]+parlen
            d=I[M].sum(axis=0,dtype=np.int16)
            assert d[top]==L and np.all(d[I]>=L)
            neutral=np.flatnonzero(I & (d==L))
            stats['tops']+=1; stats['comparable']+=int(I.sum()); stats['neutral']+=len(neutral)
            ys=M[:,neutral].T
            rows,labels=np.nonzero(up[neutral] & I[ys] & (d[ys]>L))
            survivors=Counter()
            for row,ti in zip(rows,labels):
                k=int(neutral[row]); ti=int(ti); y=int(M[ti,k])
                if (k,ti) not in cache:
                    G=gamma[k]
                    yalpha=-G+R[ti,:,None]*((A@R[ti])@G)
                    lost=[]
                    for c in np.flatnonzero(np.all(yalpha>=0,axis=0)):
                        beta=R[ti]-G[:,c]
                        assert np.array_equal(yalpha[:,c],beta)
                        bi=rid[tuple(beta)]
                        assert np.array_equal(-G[:,c]+((A@R[bi])@G[:,c])*beta,-R[ti])
                        assert up[k,bi]
                        lost.append((J[c]+1,bi))
                    cache[k,ti]=lost
                lost=cache[k,ti]
                if not lost: survivors[k]+=1
                else: survivors[k]+=0
                stats['positive ineligible' if lost else 'positive eligible']+=1
                for j,bi in lost:
                    z=M[bi,k]
                    assert I[z]
                    dy,dz=int(d[y]),int(d[z])
                    defects[dy-L,dz-L]+=1
                    if dz<dy:
                        exceptions.setdefault('drop',(weights[top],weights[k],j,roots[ti],roots[bi],L,dy,dz))
            stats['decisive']+=len(survivors)
            eligible_hist.update(survivors.values())
            if 0 in survivors.values():
                k=next(k for k in survivors if not survivors[k])
                exceptions.setdefault('no eligible positive',(weights[top],weights[k],L))
        print("E8; complement",complement,"parabolic length",parlen,dict(stats))
        print("positive eligible multiplicities",sorted(eligible_hist.items()),"exchange defect pairs",sorted(defects.items()))
        print("exceptions",exceptions)
    scan((1,),True)
    scan((1,8),False)

e8_exchange()
```
