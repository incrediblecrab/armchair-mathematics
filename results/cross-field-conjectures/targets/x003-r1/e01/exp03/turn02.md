```python
import itertools
from fractions import Fraction
from time import monotonic
import numpy as np

def certificate(params):
    h,a,b,c,s,t = params
    B = np.array([[h,a+s,t-b],[h,c+s,t+a-b],[h,s,t]], dtype=np.int64)
    C = np.column_stack([np.cross(B[:,(i+1)%3], B[:,(i+2)%3]) for i in range(3)])
    D = h*(a*(a-b)+b*c)
    assert np.array_equal(B.T @ C, D*np.eye(3,dtype=np.int64))
    def exact(M,N):
        cap = int(np.abs(M).sum(axis=0).min())
        bounds = (cap*np.abs(N).max(axis=0)//D).tolist()
        L = np.array([z for z in itertools.product(*(range(-i,i+1) for i in bounds)) if any(z)])
        X = L @ M.T
        norms = np.abs(X).sum(axis=1)
        j = int(norms.argmin())
        return int(norms[j]), bounds, L[j].tolist(), X[j].tolist()
    P,Q = exact(B,C),exact(C,B)
    print("B,C,D",B.tolist(),C.tolist(),D,"min,bounds,label,vector",P,Q,
          "product",Fraction(P[0]*Q[0],D),flush=True)
    return Fraction(P[0]*Q[0],D)

def records(p,q,D,h,a,b,c,s,t,select):
    idx = np.flatnonzero(select)
    if not len(idx):
        return None
    # Compare exact fractions, grouping by denominator instead of floating-point sorting.
    prod = p*q
    ds,inv = np.unique(D[idx],return_inverse=True)
    maxima = np.zeros(len(ds),dtype=np.int64)
    np.maximum.at(maxima,inv,prod[idx])
    k = max(range(len(ds)), key=lambda j: Fraction(int(maxima[j]),int(ds[j])))
    i = idx[np.flatnonzero((D[idx]==ds[k]) & (prod[idx]==maxima[k]))[0]]
    return Fraction(int(prod[i]),int(D[i])), tuple(map(int,(h,a[i],b[i],c[i],s[i],t[i]))), (int(p[i]),int(q[i]),int(D[i]))

best = near = interior = None
n = survived = ties = triples = 0
start = monotonic()
for h in range(1,33):
    forms = [(a,b,c) for a in range(1,3*h+1) for b in range(a+1) for c in range(a+1)
             if h*a < a*(a-b)+b*c < 2*h*a]
    triples += len(forms)
    shifts = np.arange(h*h,dtype=np.int64)
    S,T = (shifts//h)[None,:], (shifts%h)[None,:]
    size = max(1,65536//(h*h))
    for j in range(0,len(forms),size):
        a,b,c = np.array(forms[j:j+size],dtype=np.int64).T[:,:,None]
        J = a*(a-b)+b*c
        covered = np.zeros((len(a),h*h),dtype=bool)
        for u in range(4):
            x = h*u-S
            # At this x the least permissible y=h*v-t from b*x+a*y>=0
            # is also the best one for both remaining triangle inequalities.
            v = -((b*x-a*T)//(a*h))
            y = h*v-T
            covered |= ((0<=x)&(x<=a)&((a-b)*x>=c*y)&(a*x+(a-c)*y<=J))
        n += covered.size
        rows,cols = np.nonzero(~covered)
        survived += len(rows)
        if not len(rows):
            continue
        a,b,c,J = (x[rows,0] for x in (a,b,c,J))
        s,t = S[0,cols],T[0,cols]
        D = h*J
        p = np.full(len(rows),3*h,dtype=np.int64)
        q = 2*h*a
        for u,v in itertools.product(range(-2,3),repeat=2):
            if (u,v)<=(0,0):
                continue
            x,y = a*u-b*v,c*u+(a-b)*v
            med = x+y-np.minimum(0,np.minimum(x,y))-np.maximum(0,np.maximum(x,y))
            f = s*u+t*v
            k0 = (-med-f)//h
            for k in (k0,k0+1):
                g = f+h*np.clip(k,-7,7)
                p = np.minimum(p,np.abs(g)+np.abs(g+x)+np.abs(g+y))
            # For zero axial dual label, |u|,|v| <= a*||phi||_1/2
            # <= a^2/J < a/h <= 3.
            x,y = (a-b)*u-c*v,b*u+a*v
            q = np.minimum(q,h*(np.abs(x)+np.abs(y)+np.abs(x+y)))
        # h*phi has norm <2, so the axial dual label is 0 or +/-1.
        # At label +1 its negative mass is <1/2. Column ranges of width
        # a<=3h therefore give -1<=u<=5 and -4<=v<=5.
        for u in range(-1,6):
            x = h*u-s
            for v in range(-4,6):
                y = h*v-t
                i,k = (a-b)*x-c*y,b*x+a*y
                q = np.minimum(q,np.abs(i)+np.abs(k)+np.abs(J-i-k))
        prod = p*q
        args = (p,q,D,h,a,b,c,s,t)
        if np.any(prod>3*D):
            rec = records(*args,prod>3*D)
            print("COUNTEREXAMPLE",rec,"tested/survived",n,survived,flush=True)
            assert certificate(rec[1]) == rec[0]
            raise SystemExit
        ties += int(np.count_nonzero(prod==3*D))
        for kind,subset in enumerate((prod>0,prod<3*D,(b>0)&(c>0)&(b<a)&(c<a))):
            prev = (best,near,interior)[kind]
            if prev:
                subset &= prod*prev[0].denominator>D*prev[0].numerator
            rec = records(*args,subset)
            if rec is not None:
                if kind==0: best=rec
                elif kind==1: near=rec
                else: interior=rec
    if h in (1,2,3,4,6,8,12,16,20,24,28,32) or monotonic()-start>175:
        print("through h",h,"shapes/shifts/survivors/surviving ties",triples,n,survived,ties,
              "best",best,"strict",near,"interior",interior,"seconds",int(monotonic()-start),flush=True)
    if monotonic()-start>175:
        break
if best:
    assert certificate(best[1])==best[0]
if near and near!=best:
    assert certificate(near[1])==near[0]
```
