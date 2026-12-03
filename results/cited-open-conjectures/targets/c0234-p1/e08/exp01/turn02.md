```python
from math import isqrt
from random import Random

m, n = 8, 17
D = 2*m + sum(2*((d+1)//2) + n*(d//2) for d in range(1, n+1))
cutoff = next(q for q in range(D+1, 10000) if (q-D)**2 > (2*m)**2*q)
print("per-coordinate pole bound, first sufficient q:", D, cutoff)

def field(p, e):
    q = p**e
    if e == 1:
        return (q, None, lambda a,b:(a+b)%p, lambda a:(-a)%p,
                lambda a,b:a*b%p, lambda a:pow(a,-1,p), lambda a,j:pow(a,j,p))
    def scalar(a, k):
        v, place = 0, 1
        while a:
            v += (k*(a%p)%p)*place
            a //= p
            place *= p
        return v
    def add(a, b):
        if p == 2:
            return a ^ b
        v, place = 0, 1
        while a or b:
            v += ((a%p+b%p)%p)*place
            a //= p
            b //= p
            place *= p
        return v
    for code in range(1,q):
        if code%p == 0:
            continue
        corr = [scalar(code,-d) for d in range(p)]
        exp, log, a = [], [-1]*q, 1
        while a and log[a] == -1:
            log[a] = len(exp)
            exp.append(a)
            a = add(a*p%q, corr[a//(q//p)])
        if len(exp) == q-1 and a == 1:
            break
    else:
        raise ArithmeticError("no primitive modulus")
    exp *= 2
    negs = [scalar(a,-1) for a in range(q)]
    def inv(a):
        if not a:
            raise ZeroDivisionError
        return exp[q-1-log[a]]
    return (q, q+code, add, negs.__getitem__,
            lambda a,b:exp[log[a]+log[b]] if a and b else 0,
            inv, lambda a,j:exp[log[a]*j%(q-1)] if a else int(j==0))

def experiment(p,e):
    q, modulus, add, neg, mul, inv, fpow = field(p,e)
    rng = Random(170000+q)
    sub = lambda a,b:add(a,neg(b))

    def trim(f):
        while f and not f[-1]:
            f.pop()
        return f
    def padd(f,g):
        a = f[:] + [0]*max(0,len(g)-len(f))
        for i,b in enumerate(g):
            a[i] = add(a[i],b)
        return trim(a)
    def pmul(f,g):
        h = [0]*(len(f)+len(g))
        for i,a in enumerate(f):
            if a:
                for j,b in enumerate(g):
                    h[i+j] = add(h[i+j],mul(a,b))
        return trim(h)
    def divrem(f,g):
        assert g and g[-1]
        r, s = trim(f[:]), []
        s = [0]*max(0,len(r)-len(g)+1)
        ilc = inv(g[-1])
        while len(r) >= len(g):
            i = len(r)-len(g)
            s[i] = mul(r[-1],ilc)
            for j,b in enumerate(g):
                r[i+j] = sub(r[i+j],mul(s[i],b))
            trim(r)
        return s,r
    def gcd(f,g):
        while g:
            f,g = g,divrem(f,g)[1]
        return [mul(a,inv(f[-1])) for a in f] if f else []
    def powmod(f,j,g):
        a = [1]
        while j:
            if j&1:
                a = divrem(pmul(a,f),g)[1]
            j >>= 1
            if j:
                f = divrem(pmul(f,f),g)[1]
        return a
    def interpolate(pts):
        A = [1]
        for t,u in pts:
            A = pmul(A,[1,neg(t)])
        c = [0]*m
        for t,u in pts:
            den = t
            for z,_ in pts:
                if z != t:
                    den = mul(den,sub(t,z))
            scale, b = mul(u,inv(den)), 0
            for j in range(m):
                b = add(A[j],mul(t,b))
                c[j] = add(c[j],mul(scale,b))
        return A,c
    def curve_polynomial(c):
        return padd([1],[0]+pmul(c,[neg(a) for a in c]+[1]))
    def orbit_candidate():
        # A single Frobenius orbit of eight distinct curve points.
        # If y is a root of A, take t=1/y and u=c(y)/y^m.
        c = [rng.randrange(q) for _ in range(m-1)]+[rng.randrange(1,q)]
        F = curve_polynomial(c)
        y = [0,1]
        h = y
        for i in range(1,9):
            h = powmod(h,q,F)
            if i in (4,8):
                G = gcd(F,padd(h,[0,neg(1)]))
                if i == 4:
                    G4 = G
        A,r = divrem(G,G4)
        assert not r
        if len(A) != m+1:
            return None
        return [mul(a,inv(A[0])) for a in A],c
    def peel(A,c):
        assert A[0] == 1 and not divrem(curve_polynomial(c),A)[1]
        A, P = A[:], [neg(a) for a in c]+[1]
        rev = []
        for j in range(n,0,-1):
            if not A[-1] or not P[-1]:
                return None
            if j&1:
                w = mul(P[-1],inv(A[-1]))
                P = [sub(a,mul(w,b)) for a,b in zip(P,A)]
                assert P.pop() == 0
            else:
                w = mul(A[-1],inv(P[-1]))
                A = [sub(a,mul(w,b)) for a,b in zip(A,[0]+P)]
                assert A.pop() == 0
            rev.append(w)
        assert A == [1] and P == []
        return rev[::-1]
    def check(w,k):
        L,R = [0]*(k+1),[0]*(k+1)
        seen = [set(),set()]
        for j,z in enumerate(w+w):
            s = j%2
            moving,fixed = (R,L) if s else (L,R)
            seen[s].add(tuple(moving))
            assert z
            moving[0] = add(moving[0],z)
            for i in range(2,k+1):
                rhs = mul(R[0],L[i-2]) if i%4 in (2,3) else mul(L[0],R[i-2])
                moving[i] = sub(rhs,fixed[i])
                if i==2 and not s:
                    L[1] = L[2]
            assert L[1]==L[2] and R[1]==0
            assert all(add(L[i],R[i]) == (mul(R[0],L[i-2]) if i%4 in (2,3)
                       else mul(L[0],R[i-2])) for i in range(2,k+1))
        assert not any(L+R) and [len(a) for a in seen]==[17,17]

    fibers = {}
    for u in range(q):
        fibers.setdefault(mul(u,sub(u,1)),[]).append(u)
    ts = [t for t in range(1,q) if fpow(t,n) in fibers]
    for mode,limit in (("rational",250),("orbit8",6000)):
        if mode=="rational" and len(ts)<m:
            continue
        for trial in range(1,limit+1):
            if mode=="rational":
                pts = [(t,rng.choice(fibers[fpow(t,n)])) for t in rng.sample(ts,m)]
                pair = interpolate(pts)
            else:
                pair = orbit_candidate()
            if pair is None:
                continue
            A,c = pair
            w = peel(A,c)
            if w is None:
                continue
            for k in (29,30):
                check(w,k)
            print("q, modulus(base-p digits), #rational t, mode, trial:",
                  q,modulus,len(ts),mode,trial,flush=True)
            print("  A,c,w:",A,c,w,flush=True)
            return
    print("NO CERTIFICATE:",q,"rational t:",len(ts),flush=True)

for p,e in ([(2,e) for e in range(2,12)] + [(3,e) for e in range(2,7)]
            + [(p,1) for p in (5,7,11,13)]):
    experiment(p,e)
```
