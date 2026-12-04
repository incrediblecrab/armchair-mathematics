```python
from itertools import product
from collections import Counter
import time
import numpy as np

# An integer v in the search represents s*x+b, stored at x=X.
# The separate proof checks below establish validity on an infinite ray.
X = 100000
def coeff(v):
    v = np.asarray(v, dtype=np.int64)
    s = (v+X//2)//X
    return s, v-X*s

def search(mixed, M, seconds):
    start = time.monotonic()
    Z = 6*X+3
    q = M*Z
    W = np.array([[1,2,4,5,7,1,-1]] if mixed else
                 [[1,1,1,1,1],[1,-1,2,-2,3]], dtype=np.int64)
    n = W.shape[1]
    h = n+len(W)
    orders = ([q]*5+[3,3]) if mixed else [q]*5
    cap = np.array([m-1 for m in orders]+[q-1]*len(W),dtype=np.int64)
    cap = np.tile(cap,2)
    L, K = 10*q-(1 if mixed else 5), 5*q
    vals = sorted({a*Z+c for a in range(-M,M+1)
                   for c in (range(-5,6) if a in (-M,0,M) else (0,))
                   if abs(a*Z+c)<q})
    rows = []
    for T in product(vals, repeat=len(W)):
        rs = [int(-a % m) for a,m in zip(np.array(T)@W,orders)]
        for b in product(*[(r,r-m) if r else (0,) for r,m in zip(rs,orders)]):
            d = b+T
            l = sum(map(abs,d))
            if l<=K and l%2==K%2:
                rows.append((l,d))
    rows.sort()
    ds = np.array([d for l,d in rows],dtype=np.int64)
    ls = np.array([l for l,d in rows],dtype=np.int64)
    need = np.concatenate((np.maximum(ds,0),np.maximum(-ds,0)),axis=1)
    cuts = sorted({min(k,len(rows)) for k in (64,512,4096,len(rows))})
    stat = Counter()
    xmin = 0

    # Certify sum(abs(vec)) <= rhs throughout x>=xmin. Convexity
    # gives this from the left endpoint and the recession slope.
    def certify(rhs, vec=()):
        nonlocal xmin
        s,b = coeff(rhs)
        a,c = coeff(vec)
        assert s >= np.abs(a).sum()
        def ok(x):
            return s*x+b >= np.abs(a*x+c).sum()
        if not ok(xmin):
            assert ok(X)
            low,high = xmin,X
            while high-low>1:
                mid=(low+high)//2
                if ok(mid): high=mid
                else: low=mid
            xmin=high

    def identities(d):
        s,b = coeff(d)
        sq,bq = coeff(q)
        for i,m in enumerate(orders):
            st = int(s[i]+s[n:]@W[:,i])
            bt = int(b[i]+b[n:]@W[:,i])
            if m==q:
                assert st%sq==0 and bt==(st//sq)*bq
            else:
                assert st%m==bt%m==0
        assert (s.sum()-coeff(K)[0])%2==(b.sum()-coeff(K)[1])%2==0

    class Stuck(Exception): pass
    def visit(lo,U):
        stat["boxes"]+=1
        if stat["boxes"]%128==0 and time.monotonic()-start>seconds:
            raise TimeoutError
        U=np.minimum(U,lo+L-int(lo.sum()))
        r=int(U.sum())-L
        if r<0:
            certify(-r-1)
            return
        lo=np.maximum(lo,U-r)
        if lo.sum()>L:
            certify(int(lo.sum())-L-1)
            return
        for j in np.flatnonzero(lo>U):
            certify(lo[j]-U[j]-1)
            return
        delta=U[:h]-U[h:]
        first=None
        begin=0
        for end in cuts:
            req=need[begin:end]
            ok=np.all(req<=U,axis=1)
            dist=np.abs(ds[begin:end]-delta).sum(axis=1)
            ix=np.flatnonzero(ok & (dist<=L-r-K))
            if len(ix):
                ww=req[ix]
                active=ww>lo
                costs=U-ww+1
                scores=np.where(active,np.exp2(-costs/(q/7)),0).sum(axis=1)
                i=begin+int(ix[np.argmin(scores)])
                w=need[i].copy()
                d=ds[i]
                identities(d)
                certify(K,d)
                certify(L-r-K,d-delta)
                for v in np.r_[w[:h]-d,w[h:]+d]:
                    certify(v)
                stat["robust"]+=1
                break
            if first is None:
                ix=np.flatnonzero(ok & (dist<=L+r-K))
                if len(ix): first=begin+int(ix[0])
            begin=end
        else:
            if first is None:
                raise Stuck((lo.tolist(),U.tolist()))
            d=ds[first]
            identities(d)
            w=need[first].copy()
            k=(K-int(ls[first]))//2
            room=np.minimum(U[:h]-w[:h],U[h:]-w[h:])
            for j in np.argsort(-room):
                z=min(k,int(room[j]))
                w[j]+=z
                w[j+h]+=z
                k-=z
            assert k==0
            ws,wb=coeff(w)
            ss,bb=coeff(d)
            assert np.array_equal(ws[:h]-ws[h:],ss)
            assert np.array_equal(wb[:h]-wb[h:],bb)
            assert (ws.sum(),wb.sum())==coeff(K)
            for v in w: certify(v)
            stat["padded"]+=1

        # Either P contains w, or some component is below w.
        lo=lo.copy()
        for j in np.flatnonzero(w<=lo): certify(lo[j]-w[j])
        for j in sorted(np.flatnonzero(w>lo),key=lambda j:int(U[j]-w[j])):
            V=U.copy()
            V[j]=w[j]-1
            visit(lo,V)
            lo[j]=w[j]
            if lo.sum()>L:
                certify(int(lo.sum())-L-1)
                break

    name="mixed" if mixed else "two-diagonal"
    print("starting",name,"M",M,"affine rows",len(rows),flush=True)
    try:
        visit(cap*0,cap)
        print("EXHAUSTIVE PARAMETRIC COVER",name,"q =",M,"*(6*x+3), x >=",
              xmin,"first q",M*(6*xmin+3),dict(stat),flush=True)
    except Stuck as e:
        print("restricted witness grid insufficient",name,dict(stat),
              "box affine coefficients",[(coeff(v)[0].tolist(),coeff(v)[1].tolist())
                                         for v in e.args[0]],flush=True)
    except TimeoutError:
        print("incomplete",name,"current x bound",xmin,dict(stat),flush=True)

search(True,9,65)
search(False,3,110)
search(False,9,85)
```
