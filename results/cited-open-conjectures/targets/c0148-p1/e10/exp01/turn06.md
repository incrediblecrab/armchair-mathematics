```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate
from math import factorial
from struct import iter_unpack
from time import monotonic

# Independent full-vector comparison: recover the GENERIC integral-form
# Schur coefficients first, then specialize. No sorting identity is used
# to compute any coordinate, including those with singular specialized pivots.

def parts(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for v in parts(n-a, a):
            yield (a,) + v

def stat(v):
    return sum(i*a for i,a in enumerate(v))

def rep(v,d):
    n = sum(v)
    b = sorted(a+d*i for i,a in enumerate(v+(0,)*(n-len(v))))
    w = tuple(bi-d*i for i,bi in enumerate(b))
    assert min(w)>=0 and all(0<=a-b<=d for a,b in zip(w,w[1:]+(0,)))
    return tuple(filter(None,w))

def dominates(v,w):
    if len(v)>len(w):
        return False
    return all(x>=y for x,y in zip(accumulate(v),accumulate(w)))

def alternant_row(w):
    # For the Vandermonde term indexed by p, the needed monomial has
    # exponents a_i=w_i+p_i-i. Generate just permutations with a_i>=0.
    m = len(w)
    p = [-1]*m
    off, change = Counter(), defaultdict(Counter)
    def visit(i, used, parity):
        if i<0:
            moved = [j for j in range(m) if p[j]!=j]
            if not moved:
                return
            a = tuple(x+p[j]-j for j,x in enumerate(w))
            k = tuple(sorted(filter(None,a),reverse=True))
            assert k!=w and dominates(k,w)
            s = (-1)**parity
            off[k] += s
            z = change[k]
            for j in moved:
                z[a[j],m-1-p[j]] += s
                z[w[j],m-1-j] -= s
            return
        for j in range(max(0,i-w[i]),m):
            if (used>>j)&1:
                continue
            p[i] = j
            visit(i-1,used|(1<<j),
                  parity^((used&((1<<j)-1)).bit_count()&1))
    visit(m-1,0,0)
    return [(k,off[k],[(a,b,c) for (a,b),c in z.items() if c])
            for k,z in change.items()]

def generic(n):
    ps = list(parts(n,n))
    # (2.5): deg_q <= n(mu'), deg_t <= n+n(mu), and every
    # generic Schur coefficient has l1 norm <= 2^n (n!)^2
    # by the signed fillings followed by the Vandermonde alternant.
    bound = (1<<n)*factorial(n)**2
    assert bound < (1<<63)
    K = 1+max(n,n*(n-1)//2)
    rows = {w:alternant_row(w) for w in ps}
    def decode(z,v):
        if not z:
            return ()
        sign = 1 if z>0 else -1
        z = abs(z)
        size = (z.bit_length()+63)//64
        raw = z.to_bytes(8*size,'little')
        out, carry = [], 0
        for j,(u,) in enumerate(iter_unpack('<Q', raw)):
            u += carry
            carry = int(u >= 1<<63)
            c = sign*(u-(carry<<64))
            if c:
                out.append((j%K,j//K,c))
        if carry:
            out.append((size%K,size//K,sign))
        nq = sum(a*(a-1)//2 for a in v)
        assert all(a<=nq and b<=n+stat(v) for a,b,c in out)
        assert sum(abs(c) for _,_,c in out)<=bound
        return tuple(out)
    result = {}
    for v in ps:
        diag = 1
        for i,a in enumerate(v):
            for j in range(a):
                l1 = 1+sum(x>j for x in v[i+1:])
                diag *= 1-(1<<(64*(a-j-1+K*l1)))
        mon = {v:diag}
        result[v,v] = decode(diag,v)
        for w in ps:
            if w==v or not dominates(v,w):
                continue
            m = len(w)
            rhs = offset = 0
            for k,off,diff in rows[w]:
                if k not in mon:
                    continue
                z = mon[k]
                offset += z*off
                rhs += sum((z*c)<<(64*(a+K*b)) for a,b,c in diff)
            den = sum((1<<(64*(x+K*(m-1-i))))-(1<<(64*(y+K*(m-1-i))))
                      for i,(x,y) in enumerate(zip(v+(0,)*(m-len(v)),w)) if x!=y)
            assert den
            sch,r = divmod(rhs,den)
            assert r==0
            mon[w] = sch-offset
            g = decode(sch,v)
            # At q=t the ordinary P_v is s_v by (2.1).
            at_equal = Counter()
            for a,b,c in g:
                at_equal[a+b] += c
            assert not any(at_equal.values()), (v,w)
            result[v,w] = g
    return ps,result

def specialize(g,n,H,d):
    if not g:
        return ()
    terms = [(a+d*(H-b),c) for a,b,c in g]
    z = [0]*(1+max(i for i,_ in terms))
    for i,c in terms:
        z[i] += c
    while z and not z[-1]:
        z.pop()
    if not z:
        return ()
    # Divide q^{dH} [s_w]J_v by (q-1)^n as an ordinary polynomial.
    if n%2:
        z = [-a for a in z]
    for _ in range(n):
        z = list(accumulate(z))
        assert z.pop()==0
    return tuple(z)

tot = Counter()
for n in range(1,11):
    start = monotonic()
    ps,J = generic(n)
    count = Counter()
    for d in range(1,2*n+1):
        vectors = {}
        for v in ps:
            H = n+stat(v)
            coords = []
            for w in ps:
                z = specialize(J.get((v,w),()),n,H,d)
                count['coordinates'] += 1
                count['nonzero'] += bool(z)
                if z and min(z)<0:
                    i = next(i for i,c in enumerate(z) if c<0)
                    print('NEGATIVE C',v,w,d,i-d*H,z[i],flush=True)
                    raise SystemExit
                coords.append(z)
            vectors[v] = coords
        for v in ps:
            u = rep(v,d)
            if u!=v:
                count['nontrivial_vectors'] += 1
                count['nontrivial_coordinates'] += len(ps)
                assert vectors[v]==vectors[u], (n,v,u,d)
    print(n,dict(count),'sec',round(monotonic()-start,2),flush=True)
    tot.update(count)
print('TOTAL',dict(tot),flush=True)
```
