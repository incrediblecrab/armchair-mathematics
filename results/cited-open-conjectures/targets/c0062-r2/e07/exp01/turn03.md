```python
from functools import cache
from itertools import product
from collections import Counter, defaultdict
from math import factorial, prod
from hashlib import sha256
from time import monotonic

@cache
def parts(n, r, hi=100):
    if r == 1:
        return ((n,),) if 0 <= n <= hi else ()
    return tuple((a,)+p for a in range((n+r-1)//r, min(n,hi)+1)
                 for p in parts(n-a,r-1,a))

def orbit(v):
    return factorial(len(v))//prod(factorial(i) for i in Counter(v).values())

def unpack(z,b):
    if not z:
        return [0]
    sign = 1 if z>0 else -1
    z = abs(z)
    w = b//8
    raw = z.to_bytes(((z.bit_length()+b-1)//b)*w,"little")
    B = 1<<b
    p,carry = [],0
    for i in range(0,len(raw),w):
        x = int.from_bytes(raw[i:i+w],"little")+carry
        carry = int(x>=B//2)
        p.append(sign*(x-carry*B))
    if carry:
        p.append(sign)
    while len(p)>1 and not p[-1]:
        p.pop()
    return p

def pack(p,b):
    z = 0
    for x in reversed(p):
        z = (z<<b)+x
    return z

@cache
def kernel(r,k):
    b = 8*((r*(r-1)*k+9)//8)
    steps = [64**j for j in range(r-1)]+[0]
    D = {0:1}
    for a in range(k):
        for i in range(r):
            for j in range(r):
                if i==j:
                    continue
                d = steps[i]-steps[j]
                E = D.copy()
                for v,c in D.items():
                    E[v+d] = E.get(v+d,0)-(c<<(a*b))
                D = E
    L = (r-1)*k
    out = {}
    for u in parts(r*L,r,2*L):
        v = tuple(x-L for x in u)
        c = D.get(-sum(x*y for x,y in zip(v,steps)),0)
        if c:
            out[v] = unpack(c,b)
    return out

def tint(p,a):
    s,out = 0,[]
    for i in range(len(p)+a-1):
        if i<len(p): s+=p[i]
        if i>=a: s-=p[i-a]
        out.append(s)
    return out

def ratio(p,f):
    for a,v in f.items():
        if a>1:
            for _ in range(v):
                p = tint(p,a)
    for a,v in f.items():
        if a>1:
            for _ in range(-v):
                q = []
                for i in range(len(p)-a+1):
                    q.append(p[i]-(p[i-1] if i else 0)+(q[i-a] if i>=a else 0))
                assert q and tint(q,a)==p, ("inexact division",a)
                p = q
    return p

@cache
def denfac(r,k):
    f = Counter()
    for i in range(1,r):
        for j in range(1,k):
            f[k*i+j]+=1
            f[j]-=1
    assert ratio([factorial(r)],f)==kernel(r,k)[(0,)*r]
    return f

def contract(r,m,k,full=False):
    n = r*m
    b = 8*((r*(r-1)*k+(r-1).bit_length()*n+9)//8)
    @cache
    def G(a,j):
        if j==0 or j==a: return 1
        if j>a-j: return G(a,a-j)
        return G(a-1,j)+(G(a-1,j-1)<<((a-j)*b))
    D = defaultdict(dict)
    for v,p in kernel(r,k).items():
        w = tuple(m+i for i in v)
        if w[-1]<0: continue
        x,y = w[-2:]
        s = x+y
        c = orbit(v)*pack(p,b)
        table = D[w[:-2]]
        for h in range(x,s+1):
            eta = (h,s-h)
            table[eta] = table.get(eta,0)+c*G(2*h-s,h-x)
    for j in range(2,r):
        E = defaultdict(dict)
        for prefix,table in D.items():
            parent = prefix[:-1]
            N = n-sum(parent)
            s = N-prefix[-1]
            into = E[parent]
            restrict = j+1==r and not full
            for nu in parts(N,j if restrict else j+1):
                if restrict: nu += (0,)
                total = 0
                if j==2:
                    a,c,d = nu
                    for i in range(max(c,s-c),min(a,s-d)+1):
                        l = s-i
                        u = table.get((i,l))
                        if u:
                            total += G(a-c,a-i)*G(c-d,c-l)*u
                else:
                    a,c,d,e = nu
                    for i in range(max(c,s-c-d),min(a,s-d-e)+1):
                        sub = 0
                        for h in range(max(d,s-i-d),min(c,s-i-e)+1):
                            l = s-i-h
                            u = table.get((i,h,l))
                            if u:
                                sub += G(c-d,c-h)*G(d-e,d-l)*u
                        if sub: total += G(a-c,a-i)*sub
                if total: into[nu] = into.get(nu,0)+total
        D = E
    h = Counter(k*a+j for a in range(r) for j in range(1,m+1))
    f = h-denfac(r,k)
    # Counter subtraction drops negative exponents; retain them for division.
    f = h.copy()
    f.subtract(denfac(r,k))
    out = {}
    for tau in parts(n,r if full else r-1):
        z = D[()].get(tau if full else tau+(0,),0)
        p = unpack(z,b)
        assert all(x%factorial(r)==0 for x in p)
        out[tuple(x for x in tau if x)] = ratio([x//factorial(r) for x in p],f) if z else [0]
    G.cache_clear()
    return out

def conj(p):
    return tuple(sum(x>=i for x in p) for i in range(1,max(p,default=0)+1))

@cache
def augmented(p):
    # prod_j m_j(p)! times m_p, in power sums, by excluding repeated indices.
    if not p: return {():1}
    a,tail = p[0],p[1:]
    out = Counter()
    for v,c in augmented(tail).items():
        out[tuple(sorted((a,)+v,reverse=True))]+=c
    for i,x in enumerate(tail):
        nxt = tuple(sorted(tail[:i]+(a+x,)+tail[i+1:],reverse=True))
        out.subtract(augmented(nxt))
    return {v:c for v,c in out.items() if c}

@cache
def strips(mu,s):
    if not mu: return ()
    a = conj(mu)+(0,)
    out = []
    for v in product(*(range(y,x+1) for x,y in zip(mu,mu[1:]+(0,)))):
        if sum(mu)-sum(v)!=s: continue
        v = tuple(x for x in v if x)
        d = conj(v)
        d += (0,)*(len(a)-len(d))
        js = tuple(d[i]-d[i+1] for i in range(len(a)-1)
                   if a[i]==d[i] and a[i+1]>d[i+1])
        out.append((v,js))
    return out

def original_orthogonality(r,m,k,out):
    # Certify the entire proposed row in the ORIGINAL Hall-Littlewood basis.
    # Integer specialization is injective for the tested zero identities:
    # HL monomial coefficients have l1 norm <= 2^n n! (horizontal strips);
    # augmented monomial power-sum coefficients have l1 norm <= n!.
    n = r*m
    rect = (r,)*m
    C = {conj(tau):p for tau,p in out.items()}
    alphas = list(C)
    N = factorial(n)
    bound = sum(sum(map(abs,p)) for p in C.values())*len(alphas)*N**5*(2*k)**n
    b = bound.bit_length()+2
    B = 1<<b
    @cache
    def hl(mu,v):
        if not v: return int(not mu)
        return sum(prod(1-(1<<(b*j)) for j in js)*hl(eta,v[1:])
                   for eta,js in strips(mu,v[0]) if len(eta)<len(v))
    cv = {mu:pack(p,b) for mu,p in C.items()}
    hooks = Counter(k*a+j for a in range(r) for j in range(1,m+1))
    assert C[rect]==ratio([1],hooks)
    U = Counter()
    for v in alphas:
        coeff = sum(cv[mu]*hl(mu,v) for mu in C)
        mult = prod(factorial(a) for a in Counter(v).values())
        for rho,c in augmented(v).items():
            U[rho] += coeff*(N//mult)*c
    for rho in U:
        zrho = prod(rho)*prod(factorial(a) for a in Counter(rho).values())
        U[rho] *= zrho*prod(sum(1<<(b*i*j) for j in range(k)) for i in rho)
    for v in alphas:
        if v!=rect:
            assert sum(U[rho]*c for rho,c in augmented(v).items())==0, (r,m,k,v)
    hl.cache_clear()

start = monotonic()
for r in (3,4):
    num = strict = 0
    for k in (2,3,4,6):
        for m in range(1,14//r+1):
            out = contract(r,m,k,True)
            original_orthogonality(r,m,k,out)
            num += len(out)
            strict += sum(len(v)<r for v in out)
    print("original-basis exact baseline",r,"full",num,"strict",strict,
          "seconds",round(monotonic()-start,1),flush=True)

for r in (3,4):
    for m in range((15+r-1)//r,48//r+1):
        S = Counter()
        digest = sha256()
        for k in (2,3,4,6):
            out = contract(r,m,k)
            for tau,p in sorted(out.items()):
                digest.update(repr((k,tau,p)).encode())
                S["entries"]+=1
                S["positive"]+=sum(c>0 for c in p)
                for d,c in enumerate(p):
                    if c<0:
                        print("CANDIDATE",r,m,conj(tau),k,d,c,flush=True)
                        raise SystemExit
                if not any(p):
                    S["zero"]+=1
                    continue
                lo = next(i for i,c in enumerate(p) if c)
                S["gaps"]+=p[lo:].count(0)
                S["not_monic"]+=int(p[-1]!=1)
                S["low_not_one"]+=int(p[lo]!=1)
                if m==48//r and k==6 and max(tau)-min(tau)<=1 and len(tau)==r-1:
                    d = (lo+len(p)-1)//2
                    print("specimen",r,m,k,"muprime",tau,"support",lo,len(p)-1,
                          "middle",d,p[d],"sum",sum(p),flush=True)
        print("scan",r,m,dict(S),digest.hexdigest()[:20],
              "seconds",round(monotonic()-start,1),flush=True)
```
