```python
from math import prod, isqrt

rows = [
 (0,2,13,18,31,53),(0,2,13,18,41,53),(0,2,13,27,41,53),
 (0,2,13,31,41,53),(0,2,13,18,48,53),(0,1,12,22,51,53),
 (0,1,22,35,40,53),(0,2,13,18,31,52),(0,2,13,31,46,53),
 (0,2,27,38,41,53),(0,1,12,15,51,53),(0,1,12,17,30,51),
 (0,2,18,27,31,51),(0,5,22,35,40,53),(0,2,27,31,48,53),
 (0,1,12,37,40,52)]
P = (11,13,17,19,23,29,31)

def translates(S,p):
    sq = {j*j%p for j in range(p)}
    g = next(i for i in range(1,p) if i not in sq)
    return [(c,t) for c in (1,g) for t in range(p)
            if all(c*(t+i)%p in sq for i in S)]

def logs(S,p):
    # X=L/x, Y=L²y/x³. The two original infinities map to ±P0=(0,±L²).
    # All polynomial tuples below are in ascending degree.
    L = prod(S[1:])
    m = p**3
    one, X = (1,), (0,1)
    def poly(a):
        a = [i%m for i in a]
        while a and not a[-1]: a.pop()
        return tuple(a)
    def cf(a,j): return a[j] if j<len(a) else 0
    def add(a,b):
        return poly(cf(a,j)+cf(b,j) for j in range(max(len(a),len(b))))
    def scale(a,k): return poly(x*k for x in a)
    def sub(a,b): return add(a,scale(b,-1))
    def mul(a,b):
        if not a or not b: return ()
        c = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j] += x*y
        return poly(c)
    def divmon(a,u):
        assert u[-1]==1
        a = list(a)
        q = [0]*max(0,len(a)-len(u)+1)
        for j in reversed(range(len(q))):
            q[j] = a.pop()%m
            for i,t in enumerate(u[:-1]): a[j+i] -= q[j]*t
        return poly(q),poly(a)
    def red(a,u): return divmon(a,u)[1]
    def exact(a,u):
        q,r = divmon(a,u)
        assert not r
        return q
    def inv(a,u):
        a = red(a,u)
        b,k = cf(a,0),cf(a,1)
        if len(u)==2:
            return (pow(b,-1,m),) if b%p else None
        assert len(u)==3
        norm = (b*b-b*k*u[1]+k*k*u[0])%m
        return scale((b-k*u[1],-k),pow(norm,-1,m)) if norm%p else None
    def deriv(a): return poly(j*a[j] for j in range(1,len(a)))
    def evalpoly(a,z,u):
        t = ()
        for b in a[::-1]: t = red(add(mul(t,z),(b,)),u)
        return t

    F = one
    for i in S[1:]: F = mul(F,(L//i,1))
    def plus(D,E,doubling):
        u,v = D
        w,z = E
        if doubling:
            iv = inv(scale(v,2),u)
            if iv is None: return None
            h = red(mul(exact(sub(F,mul(v,v)),u),iv),u)
        else:
            iv = inv(u,w)
            if iv is None: return None
            h = red(mul(sub(z,v),iv),w)
        V = add(v,mul(u,h))
        U = mul(u,w)
        if len(U)>3:
            # Do not use a degree-4 composition whose reduction loses its
            # expected degree at p; another addition chain can be used.
            if len(U)==5 and not cf(V,3)%p: return None
            U = exact(sub(F,mul(V,V)),U)
            if not U or U[-1]%p==0: return None
            U = scale(U,pow(U[-1],-1,m))
            V = red(scale(V,-1),U)
        assert len(U)<=3 and not red(sub(F,mul(V,V)),U)
        return U,V

    def trace_log(D,E):
        # Matched divisors E-D, with two distinct nonbranch reductions.
        # Integrate dX/Y and X dX/Y to precision p³ in the unramified
        # quadratic algebra of the two roots of D's Mumford polynomial.
        u,v = D
        w,z = E
        if len(u)!=3 or (u[1]**2-4*u[0])%p==0: return None
        iv = inv(v,u)
        if iv is None: return None
        def times(a,b): return red(mul(a,b),u)
        root = X
        for _ in range(2):
            f = evalpoly(w,root,u)
            df = evalpoly(deriv(w),root,u)
            root = sub(root,times(f,inv(df,u)))
        assert not evalpoly(w,root,u)
        assert all(t%p==0 for t in sub(evalpoly(z,root,u),v))
        d = sub(root,X)
        assert all(t%p==0 for t in d)
        d2 = times(d,d)
        # 1/Y has derivative -F'/(2Y³). Terms from cubic order on
        # vanish mod p³, including denominators in the integral (p>=11).
        corr = times(times(red(deriv(F),u),iv),times(iv,iv))
        I = sub(times(d,iv),scale(times(d2,corr),pow(4,-1,m)))
        J = add(times(X,I),scale(times(d2,iv),pow(2,-1,m)))
        def tr(a): return (2*cf(a,0)-u[1]*cf(a,1))%m
        return tr(I),tr(J)

    A = {1:(X,poly([L**2]))}
    seen = {}
    evidence = []
    limit = (isqrt(p)+2)**4//8+45
    for n in range(2,limit+1):
        for i in range(1,n//2+1):
            if i not in A or n-i not in A: continue
            D = plus(A[i],A[n-i],i==n-i)
            if D is not None: break
        else: continue
        A[n] = D
        u,v = D
        if len(u)!=3 or (u[1]**2-4*u[0])%p==0 or inv(v,u) is None:
            continue
        key = tuple(tuple(cf(a,j)%p for j in range(k))
                    for a,k in ((u,3),(v,2)))
        if key not in seen:
            seen[key] = n
            continue
        h = seen[key]
        I,J = trace_log(A[h],D)
        assert I%p==J%p==0
        if not (I or J): continue
        e = 2 if I%(p*p)==J%(p*p)==0 else 1
        mod = p**(3-e)
        # (c0+c1 X)dX/Y = -(c1+c0 x/L)dx/y. Thus the original
        # annihilator is proportional to (L*I - J*x)dx/y.
        a,b = (L*(I//p**e))%mod, (-J//p**e)%mod
        if b%p:
            uv = ((a*pow(b,-1,mod))%mod,1)
        else:
            uv = (1,(b*pow(a,-1,mod))%mod)
        evidence.append((h,n,I,J,mod,uv))
        if len(evidence)==2:
            s,t = evidence
            assert (s[5][0]*t[5][1]-s[5][1]*t[5][0])%min(s[4],t[4])==0
            return evidence,(A[s[0]],A[s[1]])
    return evidence,None

units = 0
certified = []
for k,S in enumerate(rows):
    results = []
    for p in P:
        if len({i%p for i in S})!=6 or not translates(S,p): continue
        ev,divs = logs(S,p)
        if not ev:
            print("no nonzero log obtained:",S,p,flush=True)
            continue
        h,n,I,J,mod,uv = ev[0]
        results.append((p,h,n,I,J,mod,uv,len(ev)))
        if uv[1]%p:
            units += 1
            certified.append((k+1,p,uv,mod))
        if k==0:
            print("leading row witness: prime, translates, two independent disk pairs, "
                  "first pair's Mumford divisors mod p³:",
                  p,translates(S,p),ev,divs,flush=True)
    print("row",k+1,S,"(prime,h,n,I,J,precision,primitive (u,v),checks):",
          results,flush=True)
print("unit-leading row/prime certificates:",units,certified,flush=True)
```
