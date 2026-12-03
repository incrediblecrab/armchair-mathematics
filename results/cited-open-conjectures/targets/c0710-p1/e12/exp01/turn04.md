```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import xor
from math import gcd, prod, isqrt
from collections import Counter

primes = [p for p in range(2,128) if all(p%d for d in range(2,isqrt(p)+1))]
qr = {p:{i*i%p for i in range(1,p)} for p in primes}

def canon(S):
    S = sorted(S)
    g = gcd(*(i-S[0] for i in S))
    T = tuple((i-S[0])//g for i in S)
    return min(T,tuple(T[-1]-i for i in reversed(T)))

@lru_cache(None)
def model(S):
    choices = []
    for c in S:
        ds = [i-c for i in S if i != c]
        K = prod(ds)
        A = 1 if K > 0 else -1
        for p in primes:
            if K%p: continue
            vals = []
            for z in ds:
                k = 0
                while z%p == 0:
                    k += 1
                    z //= p
                vals.append(k)
            m = max(vals)
            A *= p**(m+((sum(vals)-m)%2))
        E = tuple(sorted(-A//d for d in ds))
        B = isqrt(A**5//K)
        assert B*B*K == A**5 and prod(-e for e in E) == B*B
        choices.append((max(map(abs,E)),B,c,A,E))
    _,B,c,A,E = min(choices)
    return c,A,E,B

def insert(B,v):
    while v:
        i = v.bit_length()-1
        if i not in B:
            B[i] = v
            return
        v ^= B[i]

@lru_cache(maxsize=131072)
def cl(z,p):
    assert z
    k = 0
    while z%p == 0:
        k ^= 1
        z //= p
    if p == 2:
        return 4*k+2*int(z%8 in (3,5))+int(z%4 == 3)
    return 2*k+int(z%p not in qr[p])

@lru_cache(None)
def descent(S):
    c,A,E,B = model(S)
    tors = [tuple(e-f if e != f else prod(e-g for g in E if g != e)
                  for f in E) for e in E]
    cols = [(1,-1,-1,-1,-1),(1,1,1,-1,-1)]
    bad = {2}
    for p in primes:
        ix = [i for i,e in enumerate(E) if any(f != e and (e-f)%p == 0 for f in E)]
        if ix:
            bad.add(p)
            for i in ix[1:]:
                cols.append(tuple(p if k in (ix[0],i) else 1 for k in range(5)))
    eq,detail = {},[]
    for p in sorted(bad):
        w,goal = (3,6) if p == 2 else (2,4)
        L = {}
        def pack(v):
            return sum(a<<(w*i) for i,a in enumerate(v))
        def record(v):
            assert reduce(xor,v) == 0
            insert(L,pack(v))
        for t in tors+[tuple(-e for e in E)]:
            record([cl(z,p) for z in t])
        def tryx(num,den):
            t = [num-e*den for e in E]
            if all(t):
                v = [cl(z,p)^cl(den,p) for z in t]
                if not reduce(xor,v):
                    record(v)
        if p == 2:
            for d in (2,4):
                for i in (1,3,5,7):
                    tryx(i,d)
        for e in E:
            if len(L) == goal: break
            depth = 0
            for f in E:
                if f == e: continue
                z,k = e-f,0
                while z%p == 0:
                    z //= p
                    k += 1
                depth = max(k,depth)
            for k in range(depth+4):
                for u in ((1,3,5,7) if p == 2 else range(1,p)):
                    tryx(e+u*p**k,1)
                if len(L) == goal: break
        if len(L) < goal:
            vals = range(1,8,2) if p == 2 else range(p)
            for b in vals:
                for d in vals:
                    disc = (b*b-4*d)%p
                    if p != 2 and (not disc or disc in qr[p]): continue
                    v = [cl(e*e+b*e+d,p) for e in E]
                    if reduce(xor,v): continue
                    if p == 2:
                        a0,a1 = 1,0
                        for e in E:
                            a0,a1 = (-e*a0-d*a1)%8,(a0-(e+b)*a1)%8
                        if not any((i*i-d*j*j)%8 == a0 and (2*i*j-b*j*j)%8 == a1
                                   for i in range(8) for j in range(8)):
                            continue
                    record(v)
                    if len(L) == goal: break
                if len(L) == goal: break
        assert len(L) <= goal
        if len(L) == goal:
            v = [pack([cl(z,p) for z in col]) for col in cols]
            for i in sorted(L,reverse=True):
                v = [z^L[i] if z>>i&1 else z for z in v]
            for j in range(5*w):
                insert(eq,sum(((z>>j)&1)<<i for i,z in enumerate(v)))
        detail.append((p,len(L),goal,len(eq)))
    r = len(cols)-len(eq)-4
    assert r >= 0
    return r,len(cols),detail

# All arithmetic below is modulo p^2, using ONLY good addition charts.
# In particular, degree-four reduction is rejected when the interpolating
# cubic has nonunit leading coefficient: a point near infinity could
# otherwise be silently lost in reduction over this non-field.
@lru_cache(None)
def disk(S,p):
    c,A,E,B = model(S)
    if p < 7 or A*B%p == 0 or len({e%p for e in E}) != 5:
        return None
    M = p*p
    def trim(v):
        a = [z%M for z in v]
        while a and not a[-1]: a.pop()
        return tuple(a)
    def add(a,b,sgn=1):
        z = list(a)+[0]*max(0,len(b)-len(a))
        for i,k in enumerate(b): z[i] += sgn*k
        return trim(z)
    def mul(a,b):
        if not a or not b: return ()
        v = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                v[i+j] += x*y
        return trim(v)
    def div(a,b):
        assert b[-1] == 1
        a = list(a)
        q = [0]*max(0,len(a)-len(b)+1)
        for j in reversed(range(len(q))):
            q[j] = v = a[j+len(b)-1]%M
            for i,k in enumerate(b):
                a[i+j] -= v*k
        return trim(q),trim(a[:len(b)-1])
    def rem(a,b): return div(a,b)[1]
    def exact(a,b):
        q,r = div(a,b)
        assert not r
        return q
    def inv(a,u):
        t = rem(a,u)+(0,0)
        if len(u) == 2:
            norm,h = t[0],(1,)
        else:
            assert len(u) == 3
            a0,a1 = t[:2]
            norm = a0*a0-u[1]*a0*a1+u[0]*a1*a1
            h = (a0-u[1]*a1,-a1)
        if norm%p == 0: return None
        return trim(z*pow(norm,-1,M) for z in h)
    f = (1,)
    for e in E: f = mul(f,(-e,1))
    D = ((0,1),(B%M,))
    def compose(P,Q,doubling):
        u,v = P
        z,t = Q
        if doubling:
            iv = inv(trim(2*a for a in v),u)
            if iv is None: return None
            k = rem(mul(exact(add(f,mul(v,v),-1),u),iv),u)
        else:
            iv = inv(u,z)
            if iv is None: return None
            k = rem(mul(add(t,v,-1),iv),z)
        U,V = mul(u,z),add(v,mul(u,k))
        if len(U) == 5 and (len(V) != 4 or V[-1]%p == 0):
            return None
        if len(U) > 3:
            W = exact(add(f,mul(V,V),-1),U)
            assert len(W) == 3 and W[-1]%p
            U = trim(a*pow(W[-1],-1,M) for a in W)
            V = rem(trim(-a for a in V),U)
        assert not rem(add(f,mul(V,V),-1),U)
        return U,V

    # A collision jD == kD mod p, j != k, suffices; no Jacobian order
    # estimate or presumed generator is needed for a positive certificate.
    pts = {1:D}
    seen = {}
    stale = 0
    for n in range(2,min(2800,(p+2*isqrt(p)+5)**2//8+50)):
        P = None
        for i in range(1,min(n//2,18)+1):
            if i in pts and n-i in pts:
                P = compose(pts[n-i],pts[i],2*i == n)
                if P is not None: break
        if P is None:
            stale += 1
            if stale >= 18: break
            continue
        stale = 0
        pts[n] = P
        u,v = P
        if len(u) != 3 or (u[1]**2-4*u[0])%p == 0: continue
        iv = inv(trim(2*a for a in v),u)
        if iv is None: continue
        key = (tuple(a%p for a in u),tuple(a%p for a in (v+(0,0))[:2]))
        if key not in seen:
            seen[key] = n
            continue
        j = seen[key]
        old,ov = pts[j]
        b = trim((u[i]-old[i])//p for i in range(2))
        h = rem(mul(b,iv),u)
        h1 = rem(mul((0,1),h),u)
        l0,l1 = (-((t+(0,0))[1])%p for t in (h,h1))
        if l1: return (j,n,l0,l1,old,ov,u,v)
        if l0: return None  # nonzero direction, but not transverse at X=0
        if n-j < p: return None  # inconclusive; never use as a certificate
    return None

@lru_cache(None)
def choices(S,p):
    return tuple((sgn,t) for sgn,R in ((1,qr[p]|{0}),(-1,set(range(p))-qr[p]))
                 for t in range(p) if all((t+i)%p in R for i in S))

target = (0,1,6,8,11,19,23)
holes = [(0,1,2,4,10,15,22),(0,1,2,4,10,17,22),
         (0,1,2,4,10,21,22),(0,1,2,4,11,15,22)]
cal = canon((0,6,15,21,22,23))
sevens = set([target]+holes)
for old in target:
    for new in set(range(35))-set(target):
        T = sorted((set(target)-{old})|{new})
        sevens.add(tuple(i-T[0] for i in T))
anchors = {P:{canon(J) for J in combinations(P,6)} for P in sevens}
shapes = sorted(set.union(*anchors.values())|{cal})
one = [S for S in shapes if descent(S)[0] <= 1]
print("full-image descent rank histogram:",Counter(descent(S)[0] for S in shapes))
for p in (19,47,59,67,73,79):
    w = disk(cal,p)
    print("safe-chart calibration",p,w)
    if p == 59 and w:
        print("p=59 direction agrees with reported line:",w[2] == 0 and w[3] != 0)

forbid = {}
for S in one:
    for p in primes:
        if p >= 7 and len({i%p for i in S}) == 6 and not choices(S,p) and disk(S,p):
            forbid[S] = p
            break
print("rank-at-most-one sextets, outright forbidden, witness-prime histogram:",
      len(one),len(forbid),sorted(Counter(forbid.values()).items()))
status, proofs = Counter(),{}
for P,AA in anchors.items():
    fast = sorted((forbid[S],S) for S in AA if S in forbid)
    if fast:
        status["impossible sextet"] += 1
        proofs[P] = ("sextet",fast[0])
        continue
    low = [S for S in sorted(AA) if S in one]
    if not low:
        status["no rank-one anchor"] += 1
        continue
    lo = P[-1]-69
    windows = [((1<<70)-1)<<(s-lo) for s in range(lo,1)]
    pool = {(1<<(70-lo))-1}
    trace = []
    for p in sorted((p for p in primes if p>=7),key=lambda p:(len(choices(P,p)),p)):
        S = next((S for S in low if len({i%p for i in S}) == 6 and disk(S,p)),None)
        if S is None: continue
        opts = choices(P,p)
        masks = []
        for sgn,t in opts:
            R = qr[p]|{0} if sgn == 1 else set(range(p))-qr[p]
            masks.append(sum(1<<(i-lo) for i in range(lo,70) if (t+i)%p in R))
        if len(pool)*len(masks) > 100000: continue
        new = set()
        for m in pool:
            for b in masks:
                z = m&b
                if any((z&w).bit_count() >= 14 for w in windows):
                    new.add(z)
        trace.append((p,S,len(opts),len(pool),len(new)))
        pool = new
        if not pool: break
    if not pool:
        status["seven/window intersection"] += 1
        proofs[P] = ("intersection",trace)
    else:
        status["modular survivor"] += 1
print("status for all",len(sevens),"target-neighborhood patterns:",dict(status))
for P in [target]+holes:
    print("specified seven",P,proofs.get(P,"unresolved"))
    if P in proofs and proofs[P][0] == "sextet":
        p,S = proofs[P][1]
        print("certificate: S; (c,A,roots,B); descent; p; (j,n,log0,log1,u_j,v_j,u_n,v_n); translates:",
              S,model(S),descent(S),p,disk(S,p),choices(S,p))
print("first nontrivial intersection:",
      next(((P,v) for P,v in proofs.items() if v[0]=="intersection" and len(v[1])>1),None))
```
