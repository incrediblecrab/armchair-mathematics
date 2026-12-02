```python
from collections import Counter
from functools import cache
from itertools import accumulate, zip_longest
from fractions import Fraction
from math import comb, prod
from time import monotonic
import numpy as np

start = monotonic()
I64 = (1 << 63) - 1

@cache
def parts(n, m=None):
    if n == 0:
        return ((),)
    m = n if m is None else min(n, m)
    return tuple((i,) + p for i in range(1, m + 1) for p in parts(n-i, i))

@cache
def conj(p):
    return tuple(sum(x >= j for x in p) for j in range(1, max(p, default=0)+1))

@cache
def vertical(p, w):
    return all(y-x in (0, 1) for x, y in zip_longest(p, w, fillvalue=0))

def dominates(w, p):
    return all(x >= y for x, y in zip_longest(accumulate(w), accumulate(p), fillvalue=sum(w)))

@cache
def hooks(p):
    return {(i, j): (x-j-1, conj(p)[j]-i-1)
            for i, x in enumerate(p) for j in range(x)}

@cache
def cfac(p):
    return Counter((a, l+1) for a, l in hooks(p).values())

def psi(p, w):
    rows = {i for i, (x, y) in enumerate(zip_longest(p, w, fillvalue=0)) if x != y}
    cols = {j for j, (x, y) in enumerate(zip_longest(conj(p), conj(w), fillvalue=0)) if x != y}
    f = Counter()
    for (i, j), (a, l) in hooks(p).items():
        if j in cols and i not in rows:
            A, L = hooks(w)[i, j]
            f.update([(A, L+1), (a+1, l)])
            f.subtract([(A+1, L), (a, l+1)])
    return f

@cache
def gauss(n, k):
    assert 0 <= k <= n
    if k in (0, n):
        return (1,)
    z = [0]*(k*(n-k)+1)
    for i, c in enumerate(gauss(n-1, k)):
        z[i] += c
    for i, c in enumerate(gauss(n-1, k-1)):
        z[n-k+i] += c
    return tuple(z)

@cache
def edges(s, n):
    out = []
    for i, p in enumerate(parts(s)):
        for j, w in enumerate(parts(n)):
            if not vertical(p, w):
                continue
            g = (1,)
            for a, (x, y) in enumerate(zip_longest(conj(p), conj(w), fillvalue=0)):
                b = gauss(w.count(a+1), y-x)
                if len(b) > 1:
                    z = [0]*(len(g)+len(b)-1)
                    for h, c in enumerate(g):
                        for v, d in enumerate(b):
                            z[v+h] += c*d
                    g = tuple(z)
            out.append((i, j, g))
    return out

def mag(z):
    return max(abs(int(z.min())), abs(int(z.max())))

def protect(z, scale):
    return z.astype(object) if z.dtype != object and mag(z)*scale > I64 else z

def mul(z, ab):
    a, b = ab
    z = protect(z, 2)
    m, Q, T = z.shape
    out = np.zeros((m, Q+a, T+b), dtype=z.dtype)
    out[:, :Q, :T] = z
    out[:, a:, b:] -= z
    return out

def div(z, ab):
    a, b = ab
    m, Q, T = z.shape
    assert (a or b) and Q > a and T > b
    last = min(([(Q-1)//a] if a else []) + ([(T-1)//b] if b else []))
    z = protect(z, 1 << last.bit_length()).copy()
    s = 1
    while s <= last:
        i, j = a*s, b*s
        z[:, i:, j:] += z[:, :Q-i, :T-j]
        s *= 2
    assert not (a and z[:, Q-a:, :].any()) and not (b and z[:, :, T-b:].any())
    return z[:, :Q-a, :T-b].copy()

def sub(z, v):
    m, Q, T = z.shape
    _, H, L = v.shape
    big = z.dtype == object or v.dtype == object or mag(z)+mag(v) > I64
    out = np.zeros((m, max(Q,H), max(T,L)), dtype=object if big else np.int64)
    out[:, :Q, :T] = z
    out[:, :H, :L] -= v
    return out

B = {(): np.ones((1, 1, 1), dtype=np.int64)}

def makerow(w):
    n = sum(w)
    p = tuple(x-1 for x in w if x > 1)
    assert not any(psi(p, w).values())
    E = edges(sum(p), n)
    v = protect(B[p], sum(sum(g) for _, _, g in E))
    _, Q, T = v.shape
    z = np.zeros((len(parts(n)), Q, T+max(len(g)-1 for _, _, g in E)), dtype=v.dtype)
    for i, j, g in E:
        for h, c in enumerate(g):
            z[j, :, h:h+T] += c*v[i]
    f = cfac(w).copy()
    f.subtract(cfac(p))
    terms = [(z, f)]
    for u in parts(n):
        if u != w and vertical(p, u):
            assert dominates(w, u) and u in B
            f = psi(p, u)
            f.update(cfac(w))
            f.subtract(cfac(u))
            terms.append((B[u], f))
    den = Counter()
    for _, f in terms:
        for ab, c in f.items():
            den[ab] = max(den[ab], -c)
    out = None
    for v, f in terms:
        g = f.copy()
        g.update(den)
        assert all(c >= 0 for c in g.values())
        for ab in g.elements():
            v = mul(v, ab)
        out = v if out is None else sub(out, v)
    for ab in den.elements():
        out = div(out, ab)
    qi = np.flatnonzero(np.any(out != 0, axis=(0, 2)))
    ti = np.flatnonzero(np.any(out != 0, axis=(0, 1)))
    out = out[:, :qi[-1]+1, :ti[-1]+1]
    assert out.dtype != object or mag(out) <= I64
    return np.ascontiguousarray(out, dtype=np.int64)

def buildsize(n):
    ps = parts(n)
    q, t, u = 2, 3, 3**n
    vals = [Fraction(t**(sum(i*x for i,x in enumerate(p))-comb(len(p),2))
                     * prod(t**i-u for i in range(len(p))),
                     prod(1-t**i for m in Counter(p).values() for i in range(1,m+1)))
            for p in ps]
    for wi, w in enumerate(ps):
        Z = B[w] = makerow(w)
        diag = np.ones((1,1,1), dtype=np.int64)
        for ab in cfac(w).elements():
            diag = mul(diag, ab)
        _, Q, T = diag.shape
        assert np.array_equal(Z[wi, :Q, :T], diag[0])
        assert not Z[wi, Q:, :].any() and not Z[wi, :, T:].any()
        qpow = [q**i for i in range(Z.shape[1])]
        tpow = [t**j for j in range(Z.shape[2])]
        value = 0
        for pi, p in enumerate(ps):
            ii, jj = Z[pi].nonzero()
            if not dominates(w, p):
                assert not len(ii)
            value += vals[pi]*sum(int(c)*qpow[i]*tpow[j]
                                  for i,j,c in zip(ii,jj,Z[pi,ii,jj]))
        assert value == prod(t**i-q**j*u for i,j in hooks(w)), w
    print("Pieri and principal specialization:", n, len(ps),
          "rows;", round(monotonic()-start,1), "s", flush=True)

def direct(M, n, k, d):
    return sum(int(M[i,j])*comb(n-1+d-k*int(i)-int(j),n-1)
               for i,j in zip(*M.nonzero()) if k*int(i)+int(j) <= d)

def quotient_rows(M, n, Q, L):
    # Compute all k=1,...,L+n simultaneously, first in Z/(2^64).
    # If C bounds the decoded candidate quotient and S is the numerator
    # l1 bound, 2^n*C+S < 2^64 proves (1-t)^n A=B over Z, not just mod 2^64:
    # each coefficient of the difference lies strictly between +/-2^64.
    ks = np.arange(1, L+n+1)
    rr = np.arange(len(ks))
    js = np.arange(L+1)
    N = (Q+1)*(L+n)
    Z = np.zeros((len(ks), N), dtype=np.int64)
    mass = sum(abs(int(c)) for c in M.flat)
    assert mass <= I64
    for i, row in enumerate(M):
        if row.any():
            Z[rr[:,None], (i*ks)[:,None]+js] += row
    for _ in range(n):
        np.cumsum(Z, axis=1, out=Z)
    limit = ((1 << 64)-1-mass) >> n
    bad = (Z.max(axis=1) > limit) | (Z.min(axis=1) < -limit)
    rows = list(Z)
    for idx in np.flatnonzero(bad):
        k = int(ks[idx])
        a = np.zeros(N, dtype=object)
        for i, row in enumerate(M):
            a[i*k:i*k+L+1] += row
        for _ in range(n):
            np.cumsum(a, out=a)
        rows[idx] = a
    for k, a in enumerate(rows, 1):
        D = Q*k+L
        assert not a[max(0,D-n+1):].any(), ("division remainder", n, k)
    return rows

def univar(v):
    v = list(map(int,v))
    for s in range(257):
        if min(v) >= 0:
            return True, None
        if v[0] < 0:
            return False, (s,v[0])
        v = [a+b for a,b in zip(v,v[1:]+[0])]
    return False, None

def quadrant(C):
    C = np.array(C,dtype=object)
    for s in range(65):
        if C.min() >= 0:
            return True, None
        cx, wx = univar(C[:,0])
        cy, wy = univar(C[0,:])
        if wx is not None:
            return False, (s+wx[0],s,wx[1])
        if wy is not None:
            return False, (s,s+wy[0],wy[1])
        if not (cx and cy):
            return False, None
        C[:-1] += C[1:]
        C[:,:-1] += C[:,1:]
    return False, None

def checkpair(full, n, w, p, st):
    ii, jj = full.nonzero()
    assert len(ii)
    Q, L = int(ii.max()), int(jj.max())
    H = Q+1
    M = full[:H,:L+1]
    rows = quotient_rows(M,n,Q,L)
    st["pairs"] += 1
    st["max_L"] = max(st["max_L"], L)
    st["finite_k"] += L
    st["tail_identities"] += 1
    for k, a in enumerate(rows[:L],1):
        D = k*Q+L
        a = a[:D+1]
        neg = np.flatnonzero(a<0)
        if len(neg):
            d = int(neg[0])
            assert int(a[d]) == direct(M,n,k,d)
            raise ArithmeticError(("ACTUAL NEGATIVE",w,p,k,d,int(a[d])))
        pos = np.flatnonzero(a>0)
        st["finite_positive_coefficients"] += len(pos)
        if len(pos) and len(pos) != int(pos[-1]-pos[0]+1):
            st["finite_nongapless"] += 1

    # These n exact divisions also certify the fully activated tail:
    # its unrestricted binomial sum has total degree <= n-1 in (d,k)
    # and vanishes identically in d at n distinct k.
    sample = [a[:H*k].reshape(H,k) for k,a in enumerate(rows[L:],L+1)]
    bound = max(mag(a) for a in sample)
    dtype = np.int64 if bound*(1 << (n-1)) <= I64 else object
    sample = [np.asarray(a,dtype=dtype) for a in sample]
    fixed = np.stack([a[:,:L] for a in sample])
    inside = np.zeros((n,n,H),dtype=dtype)
    for x in range(n):
        for y in range(n-x):
            inside[x,y] = sample[x+y][:,L+x]
    st["chambers"] += H*(L+1)
    st["newton_entries"] += H*(L*n+n*(n+1)//2)
    st["positive_constants"] += int(np.count_nonzero(fixed[0]>0))+int(np.count_nonzero(inside[0,0]>0))
    F = np.empty((n,H,L),dtype=dtype)
    C = np.zeros((n,n,H),dtype=dtype)
    for j in range(n):
        F[j] = fixed[0]
        if j+1 < n:
            fixed = np.diff(fixed,axis=0)
    for b in range(n):
        line = inside[:n-b,0,:]
        for a in range(n-b):
            C[a,b] = line[0]
            if a+b+1 < n:
                line = np.diff(line,axis=0)
        if b+1 < n:
            inside = np.diff(inside,axis=1)
    assert not C[:,:,Q].any()
    st["zero_chambers"] += int(np.count_nonzero(~np.any(F!=0,axis=0)))
    st["zero_chambers"] += int(np.count_nonzero(~np.any(C!=0,axis=(0,1))))
    st["negative_newton_entries"] += int(np.count_nonzero(F<0))+int(np.count_nonzero(C<0))
    for h,r in np.argwhere(np.any(F<0,axis=0)):
        ok, witness = univar(F[:,h,r])
        if witness is not None:
            s,v = witness
            k = L+1+s
            d = int(h)*k+int(r)
            assert direct(M,n,k,d) == v < 0
            raise ArithmeticError(("ACTUAL NEGATIVE",w,p,k,d,v))
        if not ok:
            print("UNCERTIFIED fixed chamber",w,p,int(h),int(r),F[:,h,r].tolist(),flush=True)
            st["unresolved"] += 1
        else:
            st["subdivided_chambers"] += 1
    for h in np.flatnonzero(np.any(C<0,axis=(0,1))):
        ok, witness = quadrant(C[:,:,h])
        if witness is not None:
            x,y,v = witness
            k,r = L+1+x+y,L+x
            d = int(h)*k+r
            assert direct(M,n,k,d) == v < 0
            raise ArithmeticError(("ACTUAL NEGATIVE",w,p,k,d,v))
        if not ok:
            print("UNCERTIFIED interior chamber",w,p,int(h),C[:,:,h].tolist(),flush=True)
            st["unresolved"] += 1
        else:
            st["subdivided_chambers"] += 1

    if (w,p) in [((5,3,2,1),(3,3,2,2,1)), ((5,4,2,1),(4,3,2,2,1))]:
        vec = list(map(int,F[:,5,0]))
        v = sum(c*comb(1009-L-1,j) for j,c in enumerate(vec))
        assert v == direct(M,n,1009,5045)
        if n == 11:
            assert v == 6243628771018025
        print("BOUNDARY",w,p,"L",L,"h=5 r=0 Newton",vec,"k=1009 value",v,flush=True)

for n in range(1,13):
    buildsize(n)
    if n == 10:
        M = B[(4,3,2,1)][parts(10).index((3,2,2,2,1))]
        assert direct(M,10,1009,5045) == 9192832841873
    if n < 11:
        continue
    st = Counter()
    ps = parts(n)
    for wi,w in enumerate(ps,1):
        for pi,p in enumerate(ps):
            if w != p and dominates(w,p):
                checkpair(B[w][pi],n,w,p,st)
        if wi % 12 == 0:
            print("PROGRESS",n,wi,"of",len(ps),"rows",dict(st),
                  "seconds",round(monotonic()-start,1),flush=True)
    expected = sum(w!=p and dominates(w,p) for w in ps for p in ps)
    assert st["pairs"] == expected
    print("SIZE COMPLETE",n,dict(st),"seconds",round(monotonic()-start,1),flush=True)
    if st["unresolved"]:
        break
```
