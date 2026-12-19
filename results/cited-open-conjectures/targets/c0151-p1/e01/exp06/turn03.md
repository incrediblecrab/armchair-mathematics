```python
import itertools as it
import numpy as np

H = np.array([[int((i-j) % 7 in (2,3,4,5)) for j in range(7)] for i in range(7)], dtype=np.int64)
B = 3*np.eye(3, dtype=np.int64)-np.ones((3,3), dtype=np.int64)
D = 48
cores = [c for c in it.combinations(range(7),3) if H[np.ix_(c,c)].sum()==6]
orders = [(0,2,3,5,1,4,6), (0,2,4,5,3,6,1), (0,2,4,6,1,5,3),
          (0,2,5,3,1,4,6), (0,3,2,5,4,1,6), (0,3,5,1,6,2,4),
          (0,3,5,2,4,1,6)]

F, L, names = [], [], []
for rad in sorted(it.product(range(5),repeat=4),
                  key=lambda r:(len(set(r)),sum(abs(v-3) for v in r),r)):
    for core in cores:
        W = np.zeros((7,3),dtype=np.int64)
        W[list(core)] = 4*np.eye(3,dtype=np.int64)
        for i,r in zip((i for i in range(7) if i not in core),rad):
            h = H[i,list(core)]
            k = np.argmin(h) if h.sum()==2 else np.argmax(h)
            W[i,k] = r if h.sum()==2 else -r
        N = W@B@W.T
        F.append((D*H+N)**2-32**2)
        L.append(D*H*(D+2*N))
        names.append((core,rad))
F, L = np.array(F), np.array(L)
eye = np.eye(7,dtype=np.int64)
pairs = list(it.combinations(range(7),2))

def run(order, depthcap=5):
    p = list(order)
    P = F[:,p,:][:,:,p].cumsum(axis=1).cumsum(axis=2)
    l = L[:,p,:][:,:,p].cumsum(axis=1).cumsum(axis=2).diagonal(axis1=1,axis2=2)
    certificates, failures = [], []
    def evaluate(R):
        M = R.T@P@R
        v = l@R
        bad = (M>0).sum(axis=(1,2)) + (v<0).sum(axis=1)
        return bad

    def visit(R, path, bad):
        idx = int(bad.argmin())
        if bad[idx]==0:
            certificates.append((path,names[idx]))
            return
        if len(path)==depthcap:
            failures.append((path,int(bad[idx])))
            return
        # Bisect on u_i >= u_j vs u_i <= u_j, where delta = R u.
        # Each child retains one old extreme ray and gets their sum.
        best = None
        for i,j in pairs:
            A, B1 = R.copy(), R.copy()
            A[:,j] += R[:,i]
            B1[:,i] += R[:,j]
            a,b = evaluate(A),evaluate(B1)
            am,bm = int(a.min()),int(b.min())
            key = (max(am,bm), am+bm, -min(np.count_nonzero(a==am),np.count_nonzero(b==bm)),
                   -np.count_nonzero(a==am)-np.count_nonzero(b==bm))
            if best is None or key<best[0]:
                best = (key,A,B1,a,b,i,j)
            if am==bm==0:
                break
        _,A,B1,a,b,i,j = best
        visit(A,path+((i,j),),a)
        visit(B1,path+((j,i),),b)
    visit(eye,(),evaluate(eye))
    print("order",order,"certified leaves",len(certificates),"unresolved",len(failures),
          "max depth",max(len(s[0]) for s in certificates+failures))
    print("witnesses (path of zero-based ray additions src->dst; core,radii):",
          certificates[:6], "first unresolved:", failures[:2], flush=True)
    return not failures

solved = [run(o) for o in orders]
print("Fully certified size-order cones including previous turn:",353+sum(solved),"/ 360")
```
