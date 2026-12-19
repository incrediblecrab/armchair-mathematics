```python
import numpy as np

def hit_time(q, s, ordered, ell):
    # First t with (ell-1)q < L(t) <= ell*q; q means no hit.
    f = np.full(s.shape, q, dtype=np.int32)
    left = 0
    for wraps, right in enumerate((*ordered, q-1)):
        t = np.maximum(left, (s+(wraps-ell)*q+1)//2)
        ok = (t <= right) & (s+wraps*q-2*t > (ell-1)*q)
        f = np.minimum(f, np.where(ok, t, q))
        left = right+1
    return f

def check(q):
    B,C = np.indices((q,q), dtype=np.int32)
    dif = np.zeros((4,q+1), dtype=np.int64)
    hist = np.zeros(q+1, dtype=np.int64)
    m0 = max(4,q-1-(q-11)//4)
    for A in range(q):
        origin = (-A-B-C)%q
        j = (A+B+C+origin)//q
        X = np.full_like(B,(-A)%q)
        Y,Z = (-B-C)%q,(-A-C)%q
        assert np.array_equal(origin,(X+Y)%q)
        a,b,c = np.sort(np.stack((X,Y,Z)),axis=0)
        s = a+b+c
        f1 = hit_time(q,s,(a,b,c),3)
        if m0 < q:
            # For q>4*delta+10 the entire lower 3q-hole set is predicted
            # to be (a,b,b), 2m<s<=2q, 2b-a<=q+2, up to permutation.
            shape = (b==c) & (2*b-a<=q+2) & (s<=2*q)
            pred = np.where(shape,np.minimum(q,(s+1)//2),0)
            assert np.array_equal(np.maximum(m0,pred),np.maximum(m0,f1)), q
        hist += np.bincount(f1.ravel(),minlength=q+1)
        f = np.where(j==1,f1,hit_time(q,s,(a,b,c),4-j))
        start,stop = np.maximum(4,f),np.minimum(q-1,q+3-origin)
        for jj in (0,1,2,3):
            use = (j==jj) & (start<=stop)
            dif[jj] += np.bincount(start[use],minlength=q+1)
            dif[jj] -= np.bincount(stop[use]+1,minlength=q+1)
    J = dif.cumsum(axis=1)
    actual_loss = [(5+d)*q*q-1-int(J[:,q-1-d].sum()) for d in range(q-4)]
    for d in range(q-4):
        m,u = q-1-d,4+d
        if q <= 7*d+14:
            break
        # Here only j=1 can lose nonzero profiles. For sorted hole (a,b,b)
        # only (X,Y,Z)=(b,a,b) can both have j=1 and origin<=u.
        predicted_loss = sum(max(0,(s+q+2)//4-max((s+2)//3,s-q-u)+1)
                             for s in range(2*m+1,2*q+1))
        assert actual_loss[d] == predicted_loss, (q,d,actual_loss[d],predicted_loss)
        assert (predicted_loss==0) == (q>10*d+21), (q,d)
    first = next((d for d,v in enumerate(actual_loss) if v),None)
    print("q",q,"first delta missing a nonzero eligible profile",first,
          "extra losses just before/at/after",
          actual_loss[max(0,first-1):first+2] if first is not None else [],
          "boundary lower 3q holes",int(hist[q]),"boundary J",int(J[:,q-1].sum()))

for q in (9,11,13,17,19,23,25,27,31,37,41,49,81,121,243):
    check(q)
```
