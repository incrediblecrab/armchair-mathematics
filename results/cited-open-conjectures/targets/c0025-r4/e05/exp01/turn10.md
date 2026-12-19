```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product, combinations
from math import gcd, prod
import numpy as np
from sympy import divisors, factorint, totient

bound = Fraction(89, 325)

def audit_linear(p, n):
    # Here gcd(n,p-1)=1, so GL=Z x SL, PSL=SL, and conjugacy in SL
    # is the restriction of GL conjugacy without splitting.
    assert gcd(n,p-1) == 1
    N = prod(p**n-p**i for i in range(n))//(p-1)
    I = np.eye(n,dtype=np.int64)
    V = np.array(list(product(range(p), repeat=n)),dtype=np.int64)
    radix = p**np.arange(n-1,-1,-1)
    assert np.array_equal(V @ radix, np.arange(p**n))

    def det(A):
        m = len(A)
        return sum((-1)**sum(a>b for i,a in enumerate(s) for b in s[i+1:]) *
                   prod(int(A[i,j]) for i,j in enumerate(s))
                   for s in permutations(range(m))) % p

    def sl(A):
        d = det(A)
        u = next(u for u in range(1,p) if u**n*d % p == 1)
        return A*u % p

    def pmul(f,g):
        return tuple(np.convolve(f,g) % p)

    def divides(f,g):
        h = list(g)
        for k in range(len(h)-len(f), -1,-1):
            a = h[k+len(f)-1]
            for j,b in enumerate(f):
                h[k+j] = (h[k+j]-a*b) % p
        return not any(h)

    irr = []
    for e in range(1,n+1):
        for v in product(range(p),repeat=e):
            if v[0]:
                f = v+(1,)
                if not any(divides(g,f) for g in irr if 2*(len(g)-1) <= e):
                    irr.append(f)

    def companion(f):
        k = len(f)-1
        a = np.eye(k,k,k=-1,dtype=np.int64)
        a[:,-1] = -np.array(f[:-1]) % p
        return a

    # Nullities of powers of irreducibles distinguish rational canonical
    # forms, even where order and projective permutation shape coincide.
    def signature(A):
        powers = [I]
        for _ in range(n):
            powers.append(powers[-1] @ A % p)
        sig = []
        for f in irr:
            B = sum(a*X for a,X in zip(f,powers) if a) % p
            C = B
            for _ in range(n//(len(f)-1)):
                count = int(np.count_nonzero(np.all(V @ C % p == 0,axis=1)))
                sig.append(count)
                if count == 1:
                    break
                C = C @ B % p
        return tuple(sig)

    # Construct every possible elementary-divisor multiset in dimension n.
    blocks = []
    for f in irr:
        h = (1,)
        for s in range(1,n//(len(f)-1)+1):
            h = pmul(h,f)
            blocks.append((f,s,companion(h)))
    def decomps(start, left, chosen):
        if not left:
            yield chosen
        else:
            for j in range(start,len(blocks)):
                k = len(blocks[j][2])
                if k <= left:
                    yield from decomps(j,left-k,chosen+[j])

    mats, cents, toclass = [], [], {}
    for parts in decomps(0,n,[]):
        A = np.zeros_like(I)
        at, types = 0, {}
        for j in parts:
            f,s,B = blocks[j]
            e = len(B)
            A[at:at+e,at:at+e] = B
            at += e
            types.setdefault(f,[]).append(s)
        if det(A) != 1:
            continue
        cent = Fraction(1,p-1)
        for f,sizes in types.items():
            Q = p**(len(f)-1)
            cent *= Q**sum(sum(s>=k for s in sizes)**2 for k in range(1,max(sizes)+1))
            for m in Counter(sizes).values():
                for j in range(1,m+1):
                    cent *= Fraction(Q**j-1,Q**j)
        assert cent.denominator == 1 and N % cent.numerator == 0
        sig = signature(A)
        assert sig not in toclass
        toclass[sig] = len(mats)
        mats.append(A)
        cents.append(int(cent))
    assert sum(N//c for c in cents) == N

    colof, cols = {}, []
    for i,A in enumerate(mats):
        if i in colof:
            continue
        powers = [I]
        B = A
        while not np.array_equal(B,I):
            powers.append(B)
            B = B @ A % p
        d = len(powers)
        ids = [toclass[signature(B)] for k,B in enumerate(powers) if gcd(k,d)==1]
        normal = cents[i]*ids.count(i)
        assert N % normal == normal % d == 0
        diag = normal//d
        w,r = divmod(N*len(ids),d*diag)
        assert not r and w == sum(N//cents[j] for j in set(ids))
        for j in set(ids):
            assert j not in colof
            colof[j] = len(cols)
        cols.append((A,d,diag,w))
    assert len(colof)==len(mats) and sum(t[3] for t in cols)==N
    weights = [t[3] for t in cols]
    rows = []

    for k in range(1,n):
        # RREF represents every k-space exactly once.
        U = []
        coeff = np.array(list(product(range(p),repeat=k)),dtype=np.int64)
        for piv in combinations(range(n),k):
            free = [(i,j) for i,a in enumerate(piv) for j in range(a+1,n) if j not in piv]
            for vals in product(range(p),repeat=len(free)):
                B = np.zeros((k,n),dtype=np.int64)
                B[np.arange(k),piv] = 1
                for (i,j),v in zip(free,vals):
                    B[i,j] = v
                U.append(np.sort((coeff @ B % p) @ radix))
        U = np.stack(U)
        m = []
        for A,_,_,_ in cols:
            vmap = (V @ A.T % p) @ radix
            m.append(int(np.count_nonzero(np.all(np.sort(vmap[U],axis=1)==U,axis=1))))
        rows.append((f"{k}-space",len(U),m))

    def local(label, elements, expected):
        elements = {sl(A).tobytes() for A in elements}
        assert len(elements)==expected and N%expected==0
        h = Counter(colof[toclass[signature(np.frombuffer(key,dtype=np.int64).reshape(n,n))]]
                    for key in elements)
        ix = N//expected
        m = []
        for i,w in enumerate(weights):
            v,r = divmod(ix*h[i],w)
            assert not r
            m.append(v)
        rows.append((label,ix,m))

    # Multiplication and Frobenius on F_(p^n), followed by the unique
    # scalar correction into SL. No choice of primitive polynomial needed.
    X = companion(next(f for f in irr if len(f)==n+1))
    xp = [I]
    for _ in range(p*n):
        xp.append(xp[-1] @ X % p)
    e0 = I[:,0]
    F = np.column_stack([xp[p*j] @ e0 % p for j in range(n)])
    fp = [I]
    for _ in range(1,n):
        fp.append(fp[-1] @ F % p)
    local("Singer normalizer",
          (sum(a*B for a,B in zip(v,xp)) @ Y % p for v in V[1:] for Y in fp),
          n*(p**n-1)//(p-1))

    if (p,n)==(5,3):
        local("monomial subgroup",
              (I[:,s] @ np.diag(v) for s in permutations(range(n))
               for v in product(range(1,p),repeat=n)),96)
        local("conic PGL2(5)",
              (np.array([[a*a,2*a*b,b*b],[a*c,a*d+b*c,b*d],[c*c,2*c*d,d*d]],
                        dtype=np.int64) for a,b,c,d in product(range(p),repeat=4)
               if (a*d-b*c)%p),120)

    # Maximal types from the lists for L3(5) and L5(2), respectively.
    assert len(rows)==5
    results = []
    for H,ix,m in rows:
        assert sum(a*w for a,w in zip(m,weights))==N
        assert next(a for a,t in zip(m,cols) if t[1]==1)==ix
        omitted = tuple((i,d,diag,w) for i,((_,d,diag,w),v) in enumerate(zip(cols,m)) if not v)
        D = sum(t[-1] for t in omitted)
        results.append((Fraction(D,N),ix,H,D,omitted))
    best = min(r[0] for r in results)
    print(f"PSL{n}({p}): unrestricted mass {sum(weights)}, cyclic columns {len(cols)}")
    for delta,ix,H,D,omitted in sorted(results):
        print(" ",H,"index",ix,"D",D,"delta",delta,"margin",325*D-89*N)
        if delta==best or delta<=bound:
            print("  omitted (column, order, diagonal mark, mass):",omitted)
    print(" minimum gap",best-bound,flush=True)

audit_linear(5,3)
audit_linear(2,5)

# Suzuki groups: nonidentity elements partition into the Sylow 2-groups
# and the three cyclic torus types. There is one cyclic class per order.
@cache
def divs(t):
    return tuple(map(int,divisors(t)[1:]))
@cache
def phi(d):
    return int(totient(d))

@cache
def suz(e):
    q = 2**e
    r = 2**((e+1)//2)
    N = q*q*(q*q+1)*(q-1)
    normals = {1:N,2:q*q,4:2*q}
    for t,h in [(q-1,2),(q-r+1,4),(q+r+1,4)]:
        for d in divs(t):
            assert d not in normals
            normals[d] = h*t
    w = {}
    for d,normal in normals.items():
        assert normal%d==0 and N%normal==0
        w[d],rem = divmod(N*phi(d),d*(normal//d))
        assert not rem
    assert sum(w.values())==N
    return N,w

def suz_audit(e):
    q = 2**e
    r = 2**((e+1)//2)
    N,w = suz(e)
    sub = [("Borel",{1:1,2:q-1,4:q*q-q,**{d:q*q*phi(d) for d in divs(q-1)}})]
    for t,h in [(q-1,2),(q-r+1,4),(q+r+1,4)]:
        spec = {1:1,2:t,**{d:phi(d) for d in divs(t)}}
        if h==4:
            spec[4] = 2*t
        assert sum(spec.values())==t*h
        sub.append((f"N(C{t})",spec))
    for ell in factorint(e):
        f = e//int(ell)
        if f>1:
            sub.append((f"Sz(2^{f})",suz(f)[1]))
    rows = []
    for H,h in sub:
        size = sum(h.values())
        assert N%size==0 and h.keys()<=w.keys()
        ix = N//size
        m = {}
        for d,v in w.items():
            m[d],rem = divmod(ix*h.get(d,0),v)
            assert not rem
        assert m[1]==ix and sum(v*m[d] for d,v in w.items())==N
        omitted = tuple((d,v) for d,v in sorted(w.items()) if not m[d])
        D = sum(v for _,v in omitted)
        rows.append((Fraction(D,N),e,H,ix,D,N,omitted))
    return rows

rs = [r for e in range(3,64,2) for r in suz_audit(e)]
print("Sz(2^e), all 31 odd exponents 3 <= e <= 63; maximal rows",len(rs),
      "violations", [r for r in rs if r[0]<bound], "ties",[r for r in rs if r[0]==bound])
best = min(r[0] for r in rs if r[0]>bound)
print(" smallest positive gap",best-bound,"attained at",
      [r for r in rs if r[0]==best])
```
