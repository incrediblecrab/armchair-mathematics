```python
from math import comb, factorial
from time import monotonic
from sympy import ZZ
from sympy.polys.rings import ring

R, q = ring("q", ZZ)
limit = 16
B = {(0, 0): R.one}
for k in range(1, limit + 1):
    for j in range(k + 1):
        B[k, j] = B.get((k-1, j-1), 0) + q**j * B.get((k-1, j), 0)

def gammas(m):
    F, G = {("P", 0): [R.one]}, {}
    for k in range(1, limit + 1):
        for t in ("P", "T", "C"):
            if t == "C" and k < 2:
                continue
            f, h = [R.zero]*(k+1), [R.zero]*k
            for j in range(k):
                if t == "P":
                    counts = [("P", B[k,j])]
                elif t == "T":
                    counts = [("P", B.get((k-1,j),0)), ("T", B.get((k-1,j-1),0))]
                else:
                    c = B.get((k-2,j-2),0)
                    u = m*q**(2*j-2)*B.get((k-2,j-1),0) if j else 0
                    counts = [("P", B[k,j]-c), ("T", u), ("C", c)]
                d = k-j
                for a,n in counts:
                    if not n:
                        continue
                    w = (-1)**(d+1)*n
                    for i,z in enumerate(F[a,j]):
                        v = w*z
                        f[i] += v
                        h[i] += v
                        if i+d+1 <= k:
                            f[i+d+1] -= v
                        if i+d < k:
                            h[i+d] -= v
            for i in range(1,k+1):
                f[i] += f[i-1]
            F[t,k] = f
            if t == "C":
                for i in range(1,k):
                    h[i] += h[i-1]
                assert h == h[::-1]
                g = []
                for i in range((k-1)//2+1):
                    g.append(h[i]-sum(v*comb(k-1-2*a,i-a) for a,v in enumerate(g)))
                G[k] = g
    return G

def coeffs(p, shift):
    v = [0]*(int(p.degree())+1)
    for (i,),a in p.items():
        if not shift:
            v[i] = int(a)
        else:
            for j in range(i+1):
                v[j] += int(a)*comb(i,j)*shift**(i-j)
    return v

def certificate(A, S, shift):
    # Odd part z*A(z^2), even part S(z^2); their Hurwitz minors
    # are determinants of size at most N in the coefficient polynomials.
    rows = [[coeffs(p,shift) for p in row[::-1]] for row in (A,S)]
    N = 2*len(A)-1
    L = max(sum(map(abs,v)) for row in rows for v in row)
    bound = factorial(N)*L**N  # bounds the l1 norm of EVERY minor
    nb = ((2*bound).bit_length()+7)//8
    width = 8*nb

    def pack(v):
        a = 0
        for z in reversed(v):
            a = (a << width)+z
        return a

    def divide(n,d):
        if not n or d == 1:
            return n
        k = (d & -d).bit_length()-1
        assert not k or (n & -n).bit_length()-1 >= k
        u,v = divmod(n >> k,d >> k)
        assert v == 0
        return u

    a,b = [[pack(v) for v in row] for row in rows]
    D = [a[0], b[0]]  # leading coefficient, then principal Hurwitz minors
    for i in range(2,N+1):
        den = 1 if i <= 3 else D[i-3]
        c = [divide(b[0]*x-a[0]*y,den) for x,y in zip(a[1:],b[1:])] + [0]
        if c[0] == 0:
            return False, ("zero",i)
        D.append(c[0])
        a,b = b,c

    # At Q=2^width each balanced base-Q digit is the exact coefficient,
    # by the determinant bound. The first negative digit, if present,
    # necessarily sets a sign bit in the ordinary unsigned encoding.
    for i,v in enumerate(D):
        if v <= 0:
            return False, ("nonpositive value",i)
        data = v.to_bytes((v.bit_length()+7)//8,"little")
        if any(z >= 128 for z in data[nb-1::nb]):
            return False, ("negative coefficient",i)
    return True, ("number of Hurwitz minors", N, "last minor degree", (D[-1].bit_length()-1)//width)

start = monotonic()
A, U = gammas(0), gammas(1)
for r in range(6,limit+1):
    S = [v-u for u,v in zip(A[r],U[r])]
    for shift in (0,2):
        ok, info = certificate(A[r],S,shift)
        print("rank",r,"basis (q-%d)"%shift,"certified",ok,info,flush=True)
        if ok:
            break
    if monotonic()-start > 180:
        break
```
