```python
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import prod

# Independently find all q=2 zeros, then test each as a polynomial identity.
@cache
def shapes(n):
    return tuple((a,n-a-c,c) for a in range(n,-1,-1) for c in range(n+1)
                 if a >= n-a-c >= c)

def dom(p,r):
    return p[0] >= r[0] and p[0]+p[1] >= r[0]+r[1]

delta = (2,1,0)
alternant = [(e,(-1)**sum(e[i]<e[j] for i in range(3) for j in range(i+1,3)))
             for e in permutations(delta)]

@cache
def raw(p):
    # B[r,p]=[x^(r+delta)] Delta m_p.
    # A[r,p]=[x^(r+delta)] sum_i (T_{q^3,i} Delta)(T_{q,i} m_p).
    B,A = Counter(),{}
    for u in set(permutations(p)):
        for e,sgn in alternant:
            r = tuple(u[i]+e[i]-delta[i] for i in range(3))
            if r[0] >= r[1] >= r[2] >= 0:
                B[r] += sgn
                v = A.setdefault(r,Counter())
                for i in range(3):
                    v[u[i]+3*e[i]] += sgn
    assert B[p] == 1
    return {r:c for r,c in B.items() if c}, A

@cache
def dcol(p):
    # D = B^{-1} A is the three-variable Macdonald difference operator,
    # with entries in Z[q]. Store each entry as (exponent, coefficient) pairs.
    pending = {r:v.copy() for r,v in raw(p)[1].items()}
    col = {}
    for r in shapes(sum(p)):
        v = tuple((e,c) for e,c in pending.get(r,{}).items() if c)
        if not v:
            continue
        assert dom(p,r)
        col[r] = v
        for s,b in raw(r)[0].items():
            if s != r:
                assert dom(r,s)
                w = pending.setdefault(s,Counter())
                for e,c in v:
                    w[e] -= b*c
    assert dict(col[p]) == dict(Counter(p[i]+3*delta[i] for i in range(3)))
    return col

@cache
def matrix(p,r,q):
    return sum(c*q**e for e,c in dcol(p).get(r,()))

def partitions(n,cap,l):
    if not l:
        if not n:
            yield ()
        return
    for a in range(min(cap,n-l+1),(n+l-1)//l-1,-1):
        for rest in partitions(n-a,a,l-1):
            yield (a,)+rest

@cache
def reduced(top,d):
    if d < 0:
        return ()
    if not top:
        return ((),) if not d else ()
    return tuple(((a,) if a else ())+rest for h in range(min(d,top[0])+1)
                 for a in (top[0]-h,) for rest in reduced(top[1:],d-h)
                 if not rest or a >= rest[0])

@cache
def skew(top,bot,q):
    if len(bot)>len(top) or any(b>a for a,b in zip(top,bot)):
        return 0
    m = len(top)
    b = bot+(0,)*(m-len(bot))
    t = top+(0,)
    ranges = [range(max(t[i+1],b[i]), min(t[i],b[i-2] if i>=2 else t[i])+1)
              for i in range(m)]
    total = 0
    for eta0 in product(*ranges):
        eta = eta0+(0,)
        w = q**(2*(sum(top)-sum(eta)))
        for i in range(m):
            lo,hi = max(b[i],eta[i+1]),min(eta[i],b[i-1] if i else eta[i])
            if lo>hi:
                w=0
                break
            w *= q**(eta[i]-hi)*((q**(hi-lo+1)-1)//(q-1))
        total += w
    return total

@cache
def weight(lam,p,q):
    a,b,c = p
    return sum(skew(lam,B,q)*sum(skew(B,A,q)*skew(A,(),q)
                                 for A in reduced(lam[:3],sum(lam[:3])-a))
               for B in reduced(lam[:6],sum(lam[:6])-a-b))

@cache
def interval(g,m):
    return tuple(p for p in shapes(sum(g)) if dom(g,p) and dom(p,m))

def numerator(lam,I,q):
    # [m_mu] prod_{p in I\{mu}} (D-E_p) s_lam[(1+q+q^2)X].
    # Each step kills the current highest term; lower shapes outside I
    # cannot contribute to m_mu. No divisions of polynomials.
    v = {p:weight(lam,p,q) for p in I}
    for j,p in enumerate(I[:-1]):
        E = matrix(p,p,q)
        v = {r:sum(x*matrix(a,r,q) for a,x in v.items() if x and dom(a,r))-E*v[r]
             for r in I[j+1:]}
    return v[I[-1]]

def dual(mu,q):
    return prod((q**(h-j+1+3*sum(v>=j for v in mu[i+1:]))-1)//(q-1)
                for i,h in enumerate(mu) for j in range(1,h+1))

for n,expected in [(20,54),(21,69),(22,77)]:
    S = shapes(n)
    assert len({matrix(p,p,2) for p in S}) == len(S)
    L = max(sum(sum(abs(c) for e,c in dcol(p).get(r,())) for p in S) for r in S)
    # Each initial polynomial has coefficient l1 norm <= 9^n (SSYT).
    # D-E_p multiplies the maximum coordinate l1 norm by at most L+3.
    # At most 15 factors. Q exceeds EVERY coefficient magnitude of the
    # integer numerator. Thus N(Q)=0 iff N is the zero polynomial:
    # its least-degree nonzero coefficient could not be divisible by Q.
    bits = (9**n*(L+3)**15).bit_length()
    Q = 1<<bits
    count = at2 = identical = 0
    wide = None
    for l in (7,8,9):
        for lam in partitions(n,n,l):
            g = tuple(sum(lam[r:r+3]) for r in (0,3,6))
            for i,j in product(range(1,4),repeat=2):
                m = (g[0]-i,g[1]+i-j,g[2]+j)
                if not(m[0]>=m[1]>=m[2]>0 and dom(m,lam)):
                    continue
                count += 1
                I = interval(g,m)
                assert I[-1] == m and I[0] == g and len(I)<=16
                v = numerator(lam,I,2)
                if m==(11,6,4) and lam==(5,4,3,3,2,2,1,1):
                    den = prod(matrix(m,m,2)-matrix(p,p,2) for p in I[:-1])
                    f,rem = divmod(v*dual(m,2),den)
                    assert rem==0
                    print("starter independent F(2):",f,flush=True)
                if v:
                    continue
                at2 += 1
                if numerator(lam,I,Q) == 0:
                    identical += 1
                    row = (len(I),m,lam)
                    if wide is None or row>wide:
                        wide = row
                else:
                    print("NONIDENTICALLY ZERO despite zeros at 1 and 2:",m,lam,flush=True)
    print("n,pairs,q=2 zeros,identities,L,Q exponent,widest example:",
          n,count,at2,identical,L,bits,wide,flush=True)
    assert at2 == expected
```
