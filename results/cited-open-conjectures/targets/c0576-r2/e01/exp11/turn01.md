```python
import numpy as np
from itertools import product

# D = a alpha - sum_P b_P x_P - sum_L w_L x_L.
# B,T: affine plane weights (binary, nonbinary infinity line).
# u=(u3,u1,u0): affine line weights. Infinity weights: 2c and c,c,c.
def search(q, umax, pmax, cmax):
    jvals = (3,1,0)
    n = (7, 7*(q-2), (q-2)*(q-4))
    N = tuple(q*q*z for z in n)
    nb = q*q+q-6
    B,T,c = np.indices((pmax+1,pmax+1,cmax),dtype=np.int64)
    B,T,c = B.ravel(),T.ravel(),c.ravel()+1
    best, failures = None, []
    count = at_negative = negbig = vol_raised = 0
    worst_diff = None
    for u in product(range(umax+1),repeat=3):
        h,i,l = u
        # Necessary tests inside affine planes, including the marked pair.
        ok = ((B >= 3*h+(q-2)*i) & (B >= q*max(h,i)+c)
              & (T >= max(q*max(u), h+4*i+(q-4)*l, 7*i+(q-6)*l)))
        if not ok.any(): continue
        b,t,z = B[ok],T[ok],c[ok]
        s = [j*b+(q+1-j)*t for j in jvals]
        si = q*b+2*z
        # Empty flag; [L,E]; and two necessary sums from [affine point,E].
        a = np.maximum.reduce([2*z+q*np.maximum(b,t), 2*z+q*q*max(u),
                    0*z+sum(v*w for v,w in zip(n,u)),
                    (7*b+nb*t+q)//(q+1)] + [S-q*w for S,w in zip(s,u)])
        w2 = sum(v*w*w for v,w in zip(N,u))+3*z*z
        w3 = sum(v*w**3 for v,w in zip(N,u))+3*z**3
        ws = sum(v*w*w*S for v,w,S in zip(N,u,s))+3*z*z*si
        vconst = 3*ws-2*q*w3-q*(7*b**3+nb*t**3)-(2*z)**3
        def volume(x): return x**3-3*w2*x+vconst
        f2 = lambda x:x*(x-1)
        f3 = lambda x:x*(x-1)*(x-2)
        f = sum(v*f2(w) for v,w in zip(N,u))+3*f2(z)
        g = sum(v*f2(w)*S for v,w,S in zip(N,u,s))+3*f2(z)*si
        k = sum(v*f3(w) for v,w in zip(N,u))+3*f3(z)
        qconst = 3*g-2*q*k-q*(7*f3(b)+nb*f3(t))-f3(2*z)
        def score6(x): return f3(x-1)-3*f*(x+2*q-1)+qconst
        # Exact first differences: if nonnegative here they stay so.
        assert (a*a>=w2).all()
        delta2 = (a-1)*(a-2)-f
        assert (delta2>=0).all()
        dm = int(delta2.min())
        worst_diff = dm if worst_diff is None else min(worst_diff,dm)
        count += len(a)
        at_negative += int((score6(a)<0).sum())
        badvol = volume(a)<=0
        vol_raised += int(badvol.sum())
        if badvol.any():
            lo,hi = a.copy(),np.where(badvol,2*a+1,a)
            assert (volume(hi)>0).all()
            while (hi-lo>1).any():
                mid = (lo+hi)//2
                up = (hi-lo>1) & (volume(mid)<=0)
                hi = np.where((hi-lo>1) & ~up,mid,hi)
                lo = np.where(up,mid,lo)
            a = hi
        Q6,V = score6(a),volume(a)
        assert (Q6%6==0).all() and (V>0).all()
        ix = int(Q6.argmin())
        def record(ix):
            return (int(Q6[ix]//6),int(V[ix]),int(a[ix]),int(b[ix]),int(t[ix]),int(z[ix]),u)
        rec = record(ix)
        if best is None or rec<best: best = rec
        negbig += int((Q6<0).sum())
        if (Q6<0).any(): failures.append(rec)
    print("q,umax,pmax,cmax",q,umax,pmax,cmax,"surviving weight tuples",count,
          "negative before volume test",at_negative,"raised a for volume",vol_raised,
          "negative at first big a",negbig,"minimum forward score difference",worst_diff//2,
          "\nbest (Q,V,a,B,T,c,(u3,u1,u0))",best,"negative sample",sorted(failures)[:4],flush=True)

search(8,5,64,6)
search(16,3,64,4)
```
