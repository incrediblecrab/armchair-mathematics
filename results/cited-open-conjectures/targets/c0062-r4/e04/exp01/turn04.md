```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, accumulate
from math import comb, prod
from time import monotonic
import numpy as np

# Cover tails with more than one row without building an (r+2)-dimensional grid.
# Keep the last alphabet Y in its monomial symmetric basis, up to degree r.
@lru_cache(None)
def parts(n, bound=None):
    if not n:
        return ((),)
    if bound is None:
        bound = n
    return tuple((j,)+p for j in range(min(n,bound),0,-1) for p in parts(n-j,j))

@lru_cache(None)
def cross(tau):
    # [y^tau] m_eta(Y) * prod_j (1-u*y_j)/(1-t*u*y_j).
    C = Counter()
    for e in product(*(range(v+1) for v in tau)):
        s = sum(e)
        if not s:
            continue
        h = sum(v>0 for v in e)
        eta = tuple(sorted((v-w for v,w in zip(tau,e) if v>w),reverse=True))
        for j in range(h+1):
            C[s,eta,s-h+j] += (-1)**(h-j)*comb(h,j)
    return [(s,eta,b,c) for (s,eta,b),c in C.items() if c]

W = 128
T = 1 << W

@lru_cache(None)
def hlmon(shape, content):
    # HL branching. Return evaluation at T and an integer l1-norm bound.
    if not content:
        return (int(not shape),int(not shape))
    s = content[-1]
    result = bound = 0
    for v in product(*(range(lo,hi+1) for hi,lo in zip(shape,shape[1:]+(0,)))):
        if sum(shape)-sum(v)!=s:
            continue
        nu = tuple(w for w in v if w)
        val,bnd = hlmon(nu,content[:-1])
        if not bnd:
            continue
        newcols = {j for a,b in zip(shape,v) for j in range(b+1,a+1)}
        for j in set(nu):
            if j not in newcols and j+1 in newcols:
                val -= val << (W*nu.count(j))
                bnd *= 2
        result += val
        bound += bnd
    return result,bound

def structure(r):
    lam = (3*r,2*r,r)
    G = list(product(range(r+1),repeat=3))
    def head(g):
        a,b,c = g
        return (3*r-a,2*r+a-b,r+b-c)
    V = {(g,tau):tuple(sorted((v for v in head(g)+tau if v),reverse=True))
         for g in G for tau in parts(g[2])}
    targets = sorted({v for v in V.values() if v[0]<=3*r and sum(v[:2])<=5*r},
                     reverse=True)
    ops = {}
    seen = {lam}
    # The first Macdonald difference operator, multiplied by the Vandermonde:
    # sum_pi sgn(pi) (sum_i t^pi_i q^w_i - E_lambda) J_sort(w) = 0,
    # w=mu+delta-pi. Generate only permutations with w >= 0.
    for mu in targets[1:]:
        m = len(mu)
        delta = tuple(reversed(range(m)))
        lm = lam+(0,)*(m-3)
        E = list(zip(lm,delta))
        u = [0]*m
        p = [0]*m
        C = Counter()
        def visit(i, avail, sign):
            if i<0:
                nu = tuple(sorted((x for x in u if x),reverse=True))
                if nu==mu or sum(nu[:2])>5*r or nu[0]>3*r:
                    return
                assert nu in seen,(mu,nu)
                for x,y in zip(u,p):
                    C[nu,x,y] -= sign
                for x,y in E:
                    C[nu,x,y] += sign
                return
            # At the identity, the last slot takes the smallest available p.
            mask = avail & ((1 << (min(m-1,mu[i]+delta[i])+1))-1)
            while mask:
                bit = mask & -mask
                mask -= bit
                j = bit.bit_length()-1
                w = mu[i]+delta[i]-j
                if w>3*r:
                    continue
                u[i],p[i] = w,j
                parity = (avail & (bit-1)).bit_count() & 1
                visit(i-1,avail^bit,-sign if parity else sign)
        visit(m-1,(1<<m)-1,1)
        ops[mu] = [(nu,x,y,c) for (nu,x,y),c in C.items() if c]
        seen.add(mu)
    return lam,G,V,targets,ops,head

def decoder(D):
    L = D+1
    bias = (T//2)*(((1 << (W*L))-1)//(T-1))
    def decode(v):
        raw = (v+bias).to_bytes((W//8)*L,"little",signed=False)
        a = np.frombuffer(raw,dtype="<u8").reshape(L,2)
        lo = a[:,0].view("<i8")
        if np.all(a[:,1] == (np.uint64(1<<63) - (lo<0).astype(np.uint64))):
            return lo
        return np.array([int.from_bytes(raw[i:i+16],"little")-(T//2)
                         for i in range(0,len(raw),16)],dtype=object)
    return decode

def height(a):
    return max(abs(int(a.min())),abs(int(a.max())))

def finite(r, k, st):
    lam,G,V,targets,ops,head = st
    n = 6*r
    D = k*sum(comb(w,2) for w in lam)+10*r
    decJ = decoder(D)
    seed = prod(1-(1 << (W*(k*(w-j)+1+sum(x>=j for x in lam[i+1:]))))
                for i,w in enumerate(lam) for j in range(1,w+1))
    J = {lam:seed}
    Ht = {lam:height(decJ(seed))}
    for mu in targets[1:]:
        m = len(mu)
        den = Counter(k*w+m-1-i for i,w in enumerate(mu))
        den.subtract(k*w+m-1-i for i,w in enumerate(lam+(0,)*(m-3)))
        den = {d:c for d,c in den.items() if c}
        terms = Counter()
        for nu,x,y,c in ops[mu]:
            terms[nu,k*x+y] += c
        rhs = sum((c*J[nu]) << (W*d) for (nu,d),c in terms.items() if c)
        s = min(den)
        assert rhs % (1 << (W*s)) == 0
        denval = sum(c << (W*(d-s)) for d,c in den.items())
        val,rem = divmod(rhs >> (W*s),denval)
        assert rem==0,(r,k,mu)
        J[mu] = val
        Ht[mu] = height(decJ(val))
        # Uniqueness of base-T evaluation for the polynomial identity:
        # every coefficient of RHS-den*decoded(val) has magnitude < T.
        assert (sum(abs(c)*Ht[nu] for (nu,d),c in terms.items())
                +sum(map(abs,den.values()))*Ht[mu]) < T
    P = {key:J.get(v,0) for key,v in V.items()}
    J.clear()
    amp = max(Ht.values())
    for i,j in ((0,1),(0,2),(1,2)):
        shift = tuple(int(i<=u<j) for u in range(3))
        edges = [(g,tuple(a-b for a,b in zip(g,shift))) for g in G if min(g[i:j])>0]
        for g,g0 in reversed(edges):
            for tau in parts(g[2]):
                P[g,tau] -= P[g0,tau]
        for g,g0 in edges:
            for tau in parts(g[2]):
                P[g,tau] += P[g0,tau] << W
        amp *= 2*r+1
    for i in range(3):
        for g in reversed(G):
            cap = min(g[i:])
            if not cap:
                continue
            prev = [None]+[g[:i]+tuple(x-s for x in g[i:]) for s in range(1,cap+1)]
            for tau in parts(g[2]):
                P[g,tau] += sum((c*P[prev[s],eta]) << (W*b)
                                for s,eta,b,c in cross(tau) if s<=cap)
        amp *= 3**r
    Dmax = D+3*r+comb(r,2)
    decF = decoder(Dmax)
    totals = [0,0,0,0]
    bylen = Counter()
    example = None
    for g in G:
        w = head(g)
        if w!=tuple(sorted(w,reverse=True)):
            continue
        tail = {}
        for tau in parts(g[2]):
            val,bnd = P[g,tau],amp
            for sig,(prev,prevbound) in tail.items():
                M,mb = hlmon(sig,tau)
                if mb:
                    val -= M*prev
                    bnd += mb*prevbound
            tail[tau] = val,bnd
            if tau and w[-1]<tau[0]:
                continue
            assert bnd<T//2,("choose larger packing base",r,k,bnd.bit_length())
            f = decF(val)
            h = f.astype(object)
            for _ in range(n):
                h = h.cumsum()
                assert h[-1]==0
                h = h[:-1]
            mu = tuple(x for x in w+tau if x)
            bad = np.flatnonzero(h<0)
            if len(bad):
                d = int(bad[0])
                print("CANDIDATE",lam,mu,k,d,h[d],flush=True)
                return False
            nz = np.flatnonzero(h)
            assert len(nz)
            lo,hi = int(nz[0]),int(nz[-1])
            totals[0] += 1
            totals[1] += len(h)
            totals[2] += len(nz)
            totals[3] += hi-lo+1-len(nz)
            bylen[len(mu)] += 1
            if mu == (2*r,2*r,r)+(1,)*r:
                example = (lo,hi,int(h[lo]),int(h[hi]))
    assert len(targets)==totals[0]
    print("full prefix box r,k",r,k,"targets/degrees/positive/holes",totals,
          "lengths",dict(sorted(bylen.items())),"split-tail corner",example,
          "elapsed",round(monotonic()-start,1),flush=True)
    return True

start = monotonic()
for r in (4,5,6):
    st = structure(r)
    for k in sorted({2,3,4,r,r+1,2*r+1}):
        if not finite(r,k,st):
            raise SystemExit
```
