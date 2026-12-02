```python
from math import comb, prod, log2, floor
from fractions import Fraction
from itertools import product
from time import monotonic
import numpy as np

V = (0,2,2,3,2,3,3,4,2,3,3,4,4,4,4,4)
bits4 = (1,2,4,8)
axes = [tuple(i for i in range(4) if s & (1 << i)) for s in range(16)]

# In a flat, every element of a partially occupied class is a coloop
# of the restriction: exchange it with an outside clone in a circuit.
# Thus every lower interval has restriction M_T plus j Boolean coloops.
# In M_S, the allowed partial occupancies u outside the full classes T
# are exactly u(A) < p(T union A)-p(T) for all nonempty A subset S\T.
def profile(p, S, T, d):
    outside = axes[S ^ T]
    shape = tuple(d[i] for i in outside)
    coords = np.indices(shape)
    ok = np.ones(shape, dtype=bool)
    A = S ^ T
    while A:
        gap = p[T|A] - p[T]
        if gap <= 0:
            return []
        sel = [q for q,i in enumerate(outside) if A & (1<<i)]
        ok &= sum(coords[q] for q in sel) < gap
        A = (A-1) & (S^T)
    sizes = coords.sum(axis=0).ravel()
    return [(int(j), np.flatnonzero(ok.ravel() & (sizes==j)))
            for j in np.unique(sizes[ok.ravel()])]

def weight_table(p):
    r = p[-1]
    d = tuple(p[i] for i in bits4)
    D = (r-1)//2
    # In the shifted binomial basis W_s = Delta^s G(d).
    # Each gamma coefficient at the needed sizes is at most the number
    # of maximal chains, at most (2 sum d_i)^r. Signed decoding is exact.
    bits = 3 + sum(d) + r*(2*sum(d)).bit_length()
    B = 1 << bits
    L = [1,1]
    for j in range(2,r+1):
        L.append(L[-1] - B*L[-2])
    F = {}
    for S in range(16):
        shape = tuple(d[i] for i in axes[S])
        final = S == 15
        last = 0 if final else r-1-p[S]
        F[S] = []
        if last < 0:
            continue
        profiles = []
        for T in range(S):
            if (T & S) != T or not F[T]:
                continue
            groups = profile(p,S,T,d)
            if not groups:
                continue
            order = axes[S^T] + axes[T]
            perm = tuple(order.index(i) for i in axes[S])
            grouped_shape = tuple(d[i] for i in order)
            profiles.append((T,groups,perm,grouped_shape))
        for ell in range(last+1):
            a = np.zeros(shape,dtype=object)
            if S==0 and ell==0:
                a[...] = 1
            for k in range(ell):
                gap = ell-k
                a += ((1 if gap%2 else -1)*comb(ell,k)*L[gap])*F[S][k]
            for T,groups,perm,grouped_shape in profiles:
                sizeT = prod(d[i] for i in axes[T])
                buf = np.zeros((prod(d[i] for i in axes[S^T]),sizeT),dtype=object)
                for j,idx in groups:
                    value = np.zeros(tuple(d[i] for i in axes[T]),dtype=object)
                    for k in range(ell+1):
                        gap = p[S]+ell-p[T]-j-k
                        assert gap>0
                        factor = (1 if gap%2 else -1)*comb(ell,k)*L[gap-int(final)]
                        value += factor*F[T][j+k]
                    # Coefficient in the *unshifted* basis prod binom(n_i,u_i).
                    # The partial variables and full-class variables are disjoint.
                    buf[idx,:] = value.reshape(1,-1)
                a += buf.reshape(grouped_shape).transpose(perm)
            F[S].append(a)
    a = F[15][0]
    for i,t in enumerate(d):
        u = a.swapaxes(0,i)
        v = u.copy()
        for s in range(t):
            for j in range(s+1,t):
                v[s] += comb(t,j-s)*u[j]
        a = v.swapaxes(0,i)
    a = a.ravel()
    idx = np.flatnonzero(a != 0)
    y = a[idx]
    W = np.empty((len(idx),D+1),dtype=object)
    for j in range(D+1):
        nxt = (y+(B>>1)) >> bits
        W[:,j] = y-(nxt << bits)
        y = nxt
    assert not np.any(y) and idx[0]==0
    return d,idx,W

def specialize(d,idx,W,e):
    c = np.ones(len(idx),dtype=object)
    for t,b,j in zip(d,e,np.unravel_index(idx,d)):
        c *= np.array([comb(b,s) if s<=b else 0 for s in range(t)],dtype=object)[j]
    return tuple(map(int,c @ W))

def evalsign(W,t,j):
    n,q = -t.numerator,t.denominator
    y = W[:,-1].copy()
    power = 1
    for i in reversed(range(W.shape[1]-1)):
        power *= q
        y = n*y + power*W[:,i]
    return y if j%2==0 else -y

def propose_roots(w):
    g = list(map(int,w))
    D = len(g)-1
    while g and not g[-1]:
        g.pop()
    if not g:
        return None
    scale = max(map(abs,g))
    rr = np.roots([c/scale for c in g[::-1]])
    if any(abs(q.imag)>1e-7*max(1e-15,abs(q.real)) or q.real>1e-12
           for q in rr):
        return None
    return np.array(sorted(max(0.,-q.real) for q in rr) +
                    [float("inf")]*(D-len(rr)))

def dyadic(v,precision=9):
    q = Fraction(2)**(floor(log2(v))-precision)
    return round(v/float(q))*q

def certify(W):
    D = W.shape[1]-1
    assert min(W[:,0])>=0 and min(W[:,-1])>=0 and min(W[0,0],W[0,-1])>0
    if D<2:
        return [],None
    sample = sorted({0,len(W)-1,*np.linspace(0,len(W)-1,17,dtype=int)})
    rr = [propose_roots(W[i]) for i in sample]
    if any(q is None for q in rr):
        rr = [propose_roots(W[0])]
    lo = np.max(rr,axis=0)
    hi = np.min(rr,axis=0)
    pairs = []
    for j in range(1,D):
        for it in range(35):
            left,right = lo[j-1],hi[j]
            if not 0 < left < right < np.inf:
                return None,(j,"sample bands overlap",float(left),float(right))
            pair = [dyadic(left**(1-f)*right**f,9+it//4) for f in (0.32,0.68)]
            witness = None
            for t in pair:
                signs = evalsign(W,t,j)
                bad = np.flatnonzero(signs<0)
                if signs[0]<=0 or len(bad):
                    witness = int(bad[0]) if len(bad) and signs[0]>0 else 0
                    break
            if witness is None:
                pairs.append(tuple(pair))
                break
            v = propose_roots(W[witness])
            if v is None:
                return None,(j,"numeric proposal failed",witness)
            lo = np.maximum(lo,v)
            hi = np.minimum(hi,v)
        else:
            return None,(j,"proposal limit")
    assert all(0<a<=b for a,b in pairs)
    assert all(u[1]<v[0] for u,v in zip(pairs,pairs[1:]))
    return pairs,None

start=monotonic()
for k in range(1,11):
    if k>=5 and monotonic()-start>175:
        break
    p=tuple(k*t for t in V)
    d,idx,W=weight_table(p)
    if k==1:
        assert specialize(d,idx,W,(0,0,0,0)) == (30,150)
    if k==2:
        assert specialize(d,idx,W,(0,2,5,9)) == (1731321,226073452,1949048680,1841339102)
    if k<=3:
        assert len(idx)==(15,175,786)[k-1]
    print("multiple",k,"rank",p[-1],"nonzero weights",len(idx),"of",prod(d),
          "elapsed",round(monotonic()-start,1),flush=True)
    pairs,why=certify(W)
    if why:
        print("No common certificate, NOT a counterexample:",why,flush=True)
        for e in [(0,)*4,(k,)*4,(0,1,7,31),(10**4,0,0,0),
                  (0,0,10**4,10**4),(1,10,100,1000)]:
            g=specialize(d,idx,W,e)
            rr=propose_roots(g)
            if rr is None:
                print("PRIORITIZE defining kernel + square-free Sturm",p,
                      tuple(x+y for x,y in zip(d,e)),g,flush=True)
            else:
                print("numeric screening only",e,"min adjacent gamma ratio",
                      min(rr[1:]/rr[:-1]),flush=True)
    else:
        print("Exact separators z=-t:",[str(a) for a,b in pairs],
              "certified adjacent gamma magnitude ratio >",
              str(min((b/a for a,b in pairs),default=1)),flush=True)
    del W
```
