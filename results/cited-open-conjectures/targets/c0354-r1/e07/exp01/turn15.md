```python
from math import comb
from fractions import Fraction
from itertools import product
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

P = 2470802868028531
start = monotonic()

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def exact_face(x,y,b,sol,W,V,eps):
    # Recover a rational allocation on the proposed optimal face at gain=1.
    # Work in numbers of masks, so every matrix coefficient is 0, 1 or -1.
    n,m = len(W),len(V)
    eq = [{} for _ in range(n+m)]
    rhs = list(map(int,W))+list(map(int,V))
    support = np.flatnonzero(sol.x[:-1]>eps)
    for z,e in enumerate(support):
        eq[x[e]][z] = 1
        if y[e]>=0:
            eq[y[e]][z] = 1
        eq[n+b[e]][z] = 1
    nz = len(support)
    for j in np.flatnonzero(sol.slack>eps):
        eq[j][nz] = -1 if j<n else 1
        nz += 1
    piv = {}
    for j in sorted(range(n+m),key=lambda j:len(eq[j])):
        row,r = eq[j],rhs[j]
        while row:
            k = min(row)
            c = row.pop(k)
            if k not in piv:
                piv[k] = ({t:Fraction(v,c) for t,v in row.items()},Fraction(r,c))
                break
            a,s = piv[k]
            r -= c*s
            for t,v in a.items():
                h = row.get(t,0)-c*v
                if h:
                    row[t] = h
                else:
                    row.pop(t,None)
        else:
            if r:
                return None
    alloc = [0]*nz
    for k in sorted(piv,reverse=True):
        a,s = piv[k]
        alloc[k] = s-sum(v*alloc[t] for t,v in a.items())
        if alloc[k]<0:
            return None
    paid,used = [0]*n,[0]*m
    for f,e in zip(alloc,support):
        paid[x[e]] += f
        if y[e]>=0:
            paid[y[e]] += f
        used[b[e]] += f
    if all(t>=int(w) for t,w in zip(paid,W)) and all(t<=int(v) for t,v in zip(used,V)):
        return max(getattr(f,"denominator",1) for f in alloc)
    return None

def test(cuts,D):
    ks = [tuple(sorted(abs(k-30) for k in cuts if (k<30)==left)) for left in (True,False)]
    stops = ks[0]+ks[1]
    lens = tuple(b-a for k in ks for a,b in zip((0,)+k,k))
    prev = tuple(-1 if i in (0,len(ks[0])) else i-1 for i in range(len(stops)))
    types = [Counter(),Counter()]
    for z in product(*(range(d+1) for d in lens)):
        h = []
        for j,c in enumerate(z):
            h.append(c+(h[prev[j]] if prev[j]>=0 else 0))
        peak = max(2*c-k for c,k in zip(h,stops))
        left = sum(z[:len(ks[0])])
        right = sum(z[len(ks[0]):])
        m1 = 30-sum(lens[:len(ks[0])])
        m2 = 32-sum(lens[len(ks[0]):])
        core = 1
        for L,c in zip(lens,z):
            core *= C(L,c)
        for a in range(left,left+m1+1):
            for f in range(right,right+m2+1):
                u,v = 9-a,10-f
                d = -min(u,v)
                if d>0 and (d>D or peak<2*d):
                    continue
                types[int(d>0)][min(D,u),min(D,v),tuple(h),z] += core*C(m1,a-left)*C(m2,f-right)
    def unpack(t):
        uv,h,z,w = [],[],[],[]
        for (u,v,H,Z),v0 in t.items():
            uv.append((u,v))
            h.append(H)
            z.append(Z)
            w.append(v0)
        return np.array(uv,np.int16).T,np.array(h,np.int16),np.array(z,np.int16),np.array(w,np.int64)
    (U,V),J,Q,pw = unpack(types[0])
    assert int(pw.sum())==P
    if not types[1]:
        return ("empty",)
    (u,v),H,O,W = unpack(types[1])
    n = len(W)
    def fail(A,B,K):
        t = -np.minimum(u[:,None]+A,v[:,None]+B)
        F = t>0
        for j,k in enumerate(stops):
            F &= H[:,None,j]+K[:,j]-k<t
        return F
    I,T = np.where(np.triu(fail(u,v,H),1))
    t = -np.minimum(u[I]+u[T],v[I]+v[T])
    margin = [t if j<0 else t-H[I,j]-H[T,j]+stops[j] for j in prev]
    F = fail(U,V,J)
    memo,sig = {},Counter()
    for col,z in enumerate(Q):
        ok = F[:,col]
        if not ok.any():
            continue
        key = tuple(z)
        if key not in memo:
            good = np.ones(len(I),bool)
            for j,(k,c) in enumerate(zip(lens,z)):
                a = np.minimum(O[:,j],k-c)
                e = O[:,j]-a
                common = np.maximum(0,a[I]+a[T]-(k-c))+np.maximum(0,e[I]+e[T]-c)
                good &= common<margin[j]
            memo[key] = good
        # The unobserved tail on either arm cannot introduce a witness:
        # common zeros <= max(product defects there, tail length minus
        # both outsider defect counts). The first term is at most 10,
        # versus a gap of at least 12 at the end; the second gives
        # exactly the already-tested excess at the start of the tail.
        joint = memo[key]&ok[I]&ok[T]
        sig[np.packbits(ok).tobytes(),np.packbits(joint).tobytes()] += int(pw[col])
    s,p,V = [],[],[]
    for (a,b),c in sig.items():
        s.append(np.flatnonzero(np.unpackbits(np.frombuffer(a,np.uint8),count=n)))
        p.append(np.flatnonzero(np.unpackbits(np.frombuffer(b,np.uint8),count=len(I))))
        V.append(c)
    V = np.array(V,np.int64)
    m = len(V)
    extra = [set() for _ in V]
    for it in range(40):
        x,y,b = [],[],[]
        for j,(base,ps) in enumerate(zip(s,extra)):
            use = sorted(ps)
            x.extend(base)
            y.extend([-1]*len(base))
            x.extend(I[use])
            y.extend(T[use])
            b.extend([j]*(len(base)+len(use)))
        x,y,b = (np.array(a,np.int32) for a in (x,y,b))
        N = len(b)
        a = np.arange(N)
        two = y>=0
        mat = coo_matrix((np.r_[-V[b]/W[x],-V[b[two]]/W[y[two]],np.ones(N+n)],
                          (np.r_[x,y[two],n+b,np.arange(n)],
                           np.r_[a,a[two],a,np.full(n,N)])),shape=(n+m,N+1)).tocsr()
        cost = np.zeros(N+1)
        cost[-1] = -1
        sol = linprog(cost,A_ub=mat,b_ub=np.r_[np.zeros(n),np.ones(m)],
                      bounds=(0,None),method="highs",options={"time_limit":16})
        if not sol.success:
            return ("solver limit",n,m,it)
        if sol.x[-1]>=1-1e-8:
            den = 1<<43
            shares = [max(0,round(float(z)*den)) for z in sol.x[:-1]]
            paid = [0]*n
            bounds = np.searchsorted(b,np.arange(m+1))
            for j,(lo,hi) in enumerate(zip(bounds,bounds[1:])):
                over = sum(shares[lo:hi])-den
                if over>0:
                    shares[max(range(lo,hi),key=shares.__getitem__)] -= over
                assert min(shares[lo:hi])>=0 and sum(shares[lo:hi])<=den
                for e in range(lo,hi):
                    mass = shares[e]*int(V[j])
                    paid[x[e]] += mass
                    if two[e]:
                        paid[y[e]] += mass
            ratio = min(Fraction(vv,den*int(w)) for vv,w in zip(paid,W))
            if ratio>=1:
                return ("certified",str(ratio),n,m,it,int(W.sum()))
            for eps in (1e-12,0):
                denominator = exact_face(x,y,b,sol,W,V,eps)
                if denominator is not None:
                    return ("certified at 1","max mass denominator "+str(denominator),n,m,it,int(W.sum()))
        mu = -sol.ineqlin.marginals[:n]/W
        prices = -sol.ineqlin.marginals[n:]
        added = 0
        for j,ps in enumerate(p):
            if len(ps):
                diff = V[j]*(mu[I[ps]]+mu[T[ps]])-prices[j]
                pos = np.flatnonzero(diff>1e-11)
                if len(pos):
                    old = len(extra[j])
                    extra[j].update(map(int,ps[pos[np.argsort(diff[pos])[-8:]]]))
                    added += len(extra[j])-old
        if not added:
            return ("uncertified",float(sol.x[-1]),n,m,it,int(W.sum()))
    return ("iteration limit",n,m)

hard = [(24,32),(24,34),(24,36),(26,28),(26,32),(26,34),(26,36),
        (26,38),(28,32),(28,34),(28,36),(32,34),(32,36),(34,36)]
for c in hard:
    if monotonic()-start>232:
        break
    ans = test(c,2)
    print("all ranks, misses 1-2, cuts",c,ans,"elapsed",round(monotonic()-start,1),flush=True)

# Also lift the miss cap wherever the witness cuts themselves permit larger misses.
for c in [(26,28),(28,32),(32,34),(24,32),(28,36),(26,34),(24,34),(32,36),(26,36),(24,36)]:
    if monotonic()-start>232:
        break
    d = max(abs(k-30)//2 for k in c)
    if d>2:
        print("all ranks, ALL misses, cuts",c,test(c,d),"elapsed",round(monotonic()-start,1),flush=True)
```
