```python
from itertools import product
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Exhaust order seven for a disjoint insertion cycle and ONE omitted old
# second. There must be three pairs: a cycle of length two violates
# asymmetry on the tails. Label tails 0,1,2 and heads 3,4,5 in cycle order.
n = 7
u, v = np.arange(3), np.arange(3,6)
s = np.array([1,2,0])
eye = np.eye(n,dtype=np.int64)
star = np.array(list(product(range(3), repeat=6)), dtype=np.int64)
stats = Counter()

def signed(F):
    return F - ((F @ F > 0) & (F == 0) & (eye == 0)).astype(np.int64)

def inverse_test(A):
    # Faddeev-LeVerrier in exact int64 arithmetic. Intermediate entries
    # fit: each recurrence increases the max norm by at most n*(1+n/k).
    C = np.broadcast_to(eye, A.shape).copy()
    for k in range(1,n):
        C = A @ C
        tr = C.trace(axis1=1,axis2=2)
        assert np.all(tr % k == 0)
        C -= (tr//k)[:,None,None]*eye
    tr = (A @ C).trace(axis1=1,axis2=2)
    assert np.all(tr % n == 0)
    # A*C = (tr/n)*I, including when tr=0.
    d = tr//n
    ok = (d!=0) & np.all(C*np.sign(d)[:,None,None]>=0,axis=(1,2))
    return np.flatnonzero(ok), C, d

def alternative(N):
    k = len(N)
    res = linprog(np.zeros(k), A_ub=N.T, b_ub=np.zeros(k),
                  A_eq=np.ones((1,k)),b_eq=[1],bounds=(0,None),method="highs")
    def integers(z):
        f = [Fraction(float(t)).limit_denominator(100000) for t in z]
        den = lcm(*(x.denominator for x in f))
        return np.array([int(x*den) for x in f],dtype=object)
    if res.success:
        y = integers(res.x)
        assert min(y)>=0 and max(y)>0 and max(y@N)<=0
        return False,y
    res = linprog(np.ones(k), A_ub=-N,b_ub=-np.ones(k),bounds=(1,None),method="highs")
    assert res.success
    w = integers(res.x)
    assert min(w)>0 and min(N@w)>0
    return True,w

def proper_test(J,a,b):
    # The omission persists on restrictions, but only when the old second
    # still exists. Recompute all other seconds (including those lost).
    for bits in range(1,(1<<n)-1):
        ids = np.array([i for i in range(n) if bits>>i & 1])
        if a not in ids or b not in ids:
            continue  # unchanged genuine graph; not used as a certificate
        N = signed(J)[np.ix_(ids,ids)]  # replaced below by induced distances
        F = J[np.ix_(ids,ids)]
        N = F-((F@F>0)&(F==0)&~np.eye(len(ids),dtype=bool)).astype(int)
        ia,ib = list(ids).index(a),list(ids).index(b)
        if N[ia,ib]!=-1:
            continue
        N[ia,ib]=0
        strict,w = alternative(N)
        if strict:
            return ids.tolist(),w.tolist()
    return None

first = {}
for back in product(range(2),repeat=3):
    for far in product(range(3),repeat=3):
        F = np.zeros((len(star),n,n),dtype=np.int64)
        for i in u:
            F[:,u[i],u[s[i]]] = F[:,v[i],v[s[i]]] = 1
            F[:,v[s[i]],u[i]] = back[i]
            F[:,u[i],v[i-1]] = int(far[i]==1)
            F[:,v[i-1],u[i]] = int(far[i]==2)
        F[:,6,:6],F[:,:6,6] = star==1,star==2
        R = (F+F@F)>0
        good = np.ones(len(F),dtype=bool)
        for i in u:
            K = (F[:,v[i],:]>0)&~R[:,u[i],:]
            L = (F[:,:,u[i]]>0)&~R[:,:,v[i]]
            good &= K[:,v[s[i]]]&L[:,u[i-1]]&(K.sum(1)==1)&(L.sum(1)==1)
        F,R = F[good],R[good]
        stats["genuine labelled cycle instances"] += len(F)
        if not len(F): continue
        M = signed(F)
        owner,a,b = np.where(M==-1)
        # Keep the whole updated tail-by-head block exact on gain/loss cells.
        keep = ~np.any((a[:,None]==u)&(b[:,None]==v),axis=1)
        owner,a,b = owner[keep],a[keep],b[keep]
        As = M[owner].copy()
        As[np.arange(len(As)),a,b]=0
        stats["one-omission instances"] += len(As)
        candidates,C,d = inverse_test(As)
        stats["nonnegative inverse"] += len(candidates)
        for z in candidates:
            idx,A,aa,bb = owner[z],As[z],a[z],b[z]
            Bnum = C[z]*int(np.sign(d[z]))
            assert np.array_equal(A@Bnum,abs(d[z])*eye)
            w = Bnum.sum(axis=1)
            assert min(w)>0
            Js,ys = [],[]
            for mask in (7,1,2,4,3,5,6):
                J = F[idx].copy()
                D = np.zeros_like(A)
                for i in u:
                    hi = mask>>int(i)&1
                    J[u[i],v[i]] += hi
                    D[u[i],v[i]] += hi*(1+int(R[idx,u[i],v[i]]))
                    D[u[i],v[s[i]]] -= max(hi,mask>>int(s[i])&1)
                assert np.array_equal(signed(J),M[idx]+D)
                N = A+D
                if min(N@w)>0:
                    break
                strict,y = alternative(N)
                if strict: break
                assert max((y@N)@Bnum)<=0
                Js.append(J)
                ys.append((mask,y.tolist()))
            if len(ys)<7:
                stats["first successful refit at mask "+str(mask)] += 1
                continue
            stats["all seven batches blocked"] += 1
            fail = next(((k,h) for k,J in enumerate([F[idx]]+Js)
                         if (h:=proper_test(J,aa,bb)) is not None),None)
            if fail is None: stats["no strict affected proper restriction"] += 1
            key = "survives" if fail is None else "fails on restriction"
            if key not in first:
                first[key] = (np.argwhere(F[idx]).tolist(),(int(aa),int(bb)),
                              int(abs(d[z])),w.tolist(),ys,fail)
print(dict(stats))
print("first exact relaxed examples (not graph counterexamples):",first)
```
