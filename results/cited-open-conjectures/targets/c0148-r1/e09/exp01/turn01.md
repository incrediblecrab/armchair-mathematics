```python
from itertools import permutations, accumulate
from collections import Counter
from math import factorial, prod

def parts(n, width, height):
    if n == 0:
        yield ()
    elif height:
        for i in range(min(n, width), 0, -1):
            for tail in parts(n-i, i, height-1):
                yield (i,) + tail

def cells(r):
    return [(v-j-1, 1+sum(u>j for u in r[i+1:]))
            for i,v in enumerate(r) for j in range(v)]

def complement(r,N,L):
    return tuple(v for v in (L-x for x in reversed(r+(0,)*(N-len(r)))) if v)

nu, N, L = (4,4,4), 5, 7
mu = complement(nu,N,L)
n = sum(mu)
D = sum(a for a,b in cells(mu))
B = sum(b for a,b in cells(mu))
stride = D+1
# By (2.5), an individual monomial coefficient has l1 norm <= 2^n n!.
# Alternant extraction multiplies this bound by at most N!.
bound = 2**n * factorial(n) * factorial(N)
bits = (2*bound+1).bit_length()
Q = 1 << bits
mask = Q-1

def cval(r):
    return prod(1-(1 << (bits*(a+stride*b))) for a,b in cells(r))

def unpack(v):
    terms = []
    i = 0
    while v:
        z = v & mask
        if z >= Q//2:
            z -= Q
        if z:
            assert abs(z) <= bound
            b,a = divmod(i,stride)
            assert b <= B
            terms.append((a,b,z))
        v = (v-z) >> bits
        i += 1
    return terms

delta = tuple(range(N-1,-1,-1))
perms = [(w, (-1)**sum(w[i]<w[j] for i in range(N) for j in range(i+1,N)))
         for w in permutations(delta)]
v0 = nu+(0,)*(N-len(nu))
targets = [p+(0,)*(N-len(p)) for p in parts(sum(nu),nu[0],N)
           if all(x<=y for x,y in zip(accumulate(p),accumulate(v0)))]
E = sum(1 << (bits*(a+stride*b)) for a,b in zip(v0,delta))
cv, cm = cval(nu), cval(mu)
mon, generic = {}, {}
# Multiply the first Macdonald difference-operator eigen-equation by Delta.
# At x^(p+delta) its identity-permutation term has coefficient E_p-E_nu.
for p in targets:
    rhs = schur_off = 0
    for w,sign in perms[1:]:
        beta = tuple(x+y-z for x,y,z in zip(p,delta,w))
        if min(beta)<0:
            continue
        v = mon.get(tuple(sorted(beta,reverse=True)),0)
        if v:
            ew = sum(1 << (bits*(a+stride*b)) for a,b in zip(beta,w))
            rhs += sign*(ew-E)*v
            schur_off += sign*v
    if p == v0:
        mon[p] = cv
    else:
        ep = sum(1 << (bits*(a+stride*b)) for a,b in zip(p,delta))
        mon[p], rem = divmod(rhs,E-ep)
        assert not rem
    # Exact generic complement operation, not evaluation on a resonance.
    u, rem = divmod((mon[p]+schur_off)*cm,cv)
    assert not rem
    generic[complement(tuple(x for x in p if x),N,L)] = unpack(u)

def coefficient(terms,m):
    v = [0]*(B*m+D+1)
    for a,b,z in terms:
        v[a+(B-b)*m] += (-1)**n*z
    for _ in range(n):
        v = list(accumulate(v))
        assert v.pop() == 0
    assert v == v[::-1]
    return v

all5 = len(list(parts(n,n,N)))
print("mu,n,D,B; targets inside dominance ideal / all length<=5:",
      mu,n,D,B,len(targets),all5)
print("uncancelled cell-factor denominator multiset:",
      dict(Counter(cells(nu))-Counter(cells(mu))))
pos = zero = vanished = holes = 0
for m in range(1,D+1):
    supports = []
    for lam,terms in generic.items():
        v = coefficient(terms,m)
        if min(v) < 0:
            d = next(i for i,x in enumerate(v) if x<0)
            print("CANDIDATE",mu,lam,m,d,v[d],flush=True)
            raise SystemExit
        nz = [i for i,x in enumerate(v) if x]
        pos += len(nz)
        zero += len(v)-len(nz)
        vanished += not nz
        if nz:
            holes += nz[-1]-nz[0]+1-len(nz)
            supports.append((lam,nz[0],nz[-1],v[nz[0]],sum(v)))
    if m == 1:
        print("m=1 survivors (target,first,last,first coefficient,value at 1):",supports)
    elif m in (2,3,D):
        print("m, number surviving:",m,len(supports))
print("all m: positive scalars, zero scalars (ideal only), zero polynomials, internal gaps:",
      pos,zero,vanished,holes)

def contains(r,s):
    return len(r)>=len(s) and all(x>=y for x,y in zip(r,s))

inventory = Counter()
for h in range(1,14):
    for r in parts(h,h,h):
        for N1 in range(len(r),2*len(r)):
            for L1 in range(r[0],2*r[0]):
                u = complement(r,N1,L1)
                if sum(u)<14:
                    continue
                di = not contains(u,r) and not contains(r,u)
                den = bool(Counter(cells(r))-Counter(cells(u)))
                inventory[di,den] += 1
print("rectangle inventory by (diagram-incomparable, raw denominator remains):",dict(inventory))
```
