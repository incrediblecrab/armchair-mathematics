```python
from fractions import Fraction
from math import gcd
from shutil import which
from importlib.util import find_spec

def root5(n):
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 4) // 5)
    while True:
        y = (4*x + n // x**4) // 5
        if y >= x:
            assert x**5 <= n < (x+1)**5
            return x
        x = y

def convergent(p, q, k):
    # The two finite CF expansions of p/q give its two cylinder endpoints.
    if q == 1:
        return (2*p-1)**5 < 32*k and k < (p+1)**5
    b = pow(p, -1, q)
    a = (p*b-1)//q
    return ((p+a)**5 < k*(q+b)**5 and
            k*(2*q-b)**5 < (2*p-a)**5)

mods = (11, 31, 41)
residues = [{pow(j, 5, m) for j in range(m)} for m in mods]

for ell in (109, 151):
    A = [3**i for i in range(257)]
    B = [ell**i for i in range(257)]
    # Keys: (convergence required, larger numerator used).
    best = {(c,h): (0,1,None) for c in (False,True) for h in (False,True)}
    primitive_tests = 0
    signed = []

    for a in range(257):
        for b in range(257):
            T = A[a]*B[b]
            Q = A[a//5]*B[b//5]
            K = A[a%5]*B[b%5]
            r = root5(T)
            for p in ((r,) if r**5 == T else (r,r+1)):
                V = p**5
                d = V-T
                if not d or gcd(p,T) != 1:
                    continue

                if d % 2 == 0:
                    z = abs(d)//2
                    if all(z % m in rs for m,rs in zip(mods,residues)):
                        v = root5(z)
                        if v**5 == z:
                            u = v if d > 0 else -v
                            assert gcd(p,v) == 1 and p**5-2*u**5 == T
                            swap = None
                            if u > 0 and p*u > 1:
                                P2 = 2*T*p*u
                                swap = (convergent(p,u,2),
                                        str(Fraction(min(V,2*u**5)**2,P2**3)))
                            signed.append((a,b,p,u,swap))

                if K == 1 or p*Q == 1:
                    continue
                primitive_tests += 1
                ns = (min(V,T)**2, max(V,T)**2)
                D = (abs(d)*p*K*Q)**3

                def improves(c,h,den):
                    n0,d0,_ = best[c,h]
                    return ns[h]*d0 > n0*den

                for h in (False,True):
                    if improves(False,h,D):
                        best[False,h] = (ns[h],D,(a,b,p,Q,K,d))

                # At fixed T,p the score increases as q^12. Only examine
                # smaller divisors when they can improve a convergent record.
                if not any(improves(True,h,D) for h in (False,True)):
                    continue
                qs = sorted((A[i]*B[j] for i in range(a//5+1)
                             for j in range(b//5+1)), reverse=True)
                for q in qs:
                    k = T//q**5
                    den = (abs(d)*p*k*q)**3
                    if p*q == 1 or not any(improves(True,h,den) for h in (False,True)):
                        break
                    if convergent(p,q,k):
                        for h in (False,True):
                            if improves(True,h,den):
                                best[True,h] = (ns[h],den,(a,b,p,q,k,d))
                        break

    print("ell",ell,"box T count",257**2,"primitive admissible root tests",primitive_tests)
    for (c,h),(n,den,arg) in best.items():
        print("convergence required",c,"larger numerator",h,
              "max",Fraction(n,den),"at (a,b,p,q,k,d)",arg)
    print("primitive d=2u^5 among the tested roots (a,b,p,u,swapped CF and R):",signed)

print("local solver availability:",
      {x: bool(which(x)) for x in ("magma","sage","gp")},
      {x: find_spec(x) is not None for x in ("cypari2","sage","flint")})
```
