```python
from math import comb, factorial
from operator import mul

ms = (96, 128, 160, 192)
S = max(ms)
T = 5*S//4
targets = sorted({4} | set(ms) | {m-1 for m in ms})

# Gessel determinants U_k(z), z=ab. Differentiating the Toeplitz
# determinant in a,b and applying Jacobi's adjacent-minor identity gives
# U_{k+1} U_{k-1} = U_k (z U_k')' - z (U_k')^2.
# Store (s!)^2 [z^s] U_k, so all arithmetic, including division of
# series by the unit U_{k-1}, is integral.
L = 2*S-1
fac = [factorial(s) for s in range(L+1)]
sq, mixed = [], []
for s in range(L+1):
    b = [comb(s,i) for i in range(s+1)]
    sq.append([v*v for v in b])
    mixed.append([b[i]*(b[i]-(b[i-1] if i else 0)) for i in range(s+1)])

old = [1] + [0]*L
cur = [1]*(L+1)
cum = {s: [0,1] for s in targets}
for k in range(1,S):
    nxt = fac[:k+2]
    for s in range(k+2,len(cur)-1):
        a, b = mixed[s], sq[s]
        num = sum(a[i]*cur[i]*cur[s+1-i] for i in range(s+1))
        nxt.append(num - sum(b[i]*old[i]*nxt[s-i] for i in range(1,s+1)))
    if k == 1:
        assert all(v == comb(2*s,s)//(s+1) for s,v in enumerate(nxt))
    for s in targets:
        cum[s].append(nxt[s])
    old, cur = cur, nxt

R = {}
for s, u in cum.items():
    R[s] = [u[k]-u[k-1] for k in range(s,0,-1)]
    assert min(R[s]) == 1 and sum(R[s]) == fac[s]
assert R[4] == [1,9,13,1]

N = 2*S+T-5
F = [[1]*(T+1), [1,0]+[1]*(T-1)]
for j in range(1,N+1):
    a, b = F[j], F[j-1]
    h, h2 = 2*j-1, j*j
    F.append([a[0], a[1]+h*a[0]] +
             [a[r]+h*a[r-1]+a[r-2]-h2*b[r-2] for r in range(2,T+1)])
for s in targets:
    cut = (s+1)//2+1
    assert R[s][:cut] == F[s][:cut]
    assert all(f >= v for f,v in zip(F[s],R[s]))

def coeff(a,b,t):
    return sum(map(mul,a,b[t::-1]))

def ratio_bin(c,g):
    # Return (h,p): h <= 10^p C/G < h+1. No floating point.
    if not c:
        return (0,0)
    p = 6+len(str(g))-len(str(abs(c)))
    return (c*10**p//g if p >= 0 else c//(g*10**(-p)), p)

for m in ms:
    ds, cs, gs = [0]*3, [0]*3, [0]*3  # negative, zero, positive
    lo = hi = least = firstneg = None
    for t in range(m,5*m//4+1):
        for n in range(max(257,2*t-1),2*m+t-4):
            d = m+n-t
            D = coeff(R[m-1],F[n+1],t) - coeff(R[m],F[n],t)
            G = coeff(F[m-1],F[n+1],t) - coeff(F[m],F[n],t)
            C = G-D
            for counts,v in ((ds,D),(cs,C),(gs,G)):
                counts[1+(v>0)-(v<0)] += 1
            if least is None or D < least[0]:
                least = (D,n,t,d)
            if D < 0 and firstneg is None:
                firstneg = (m,n,t,d,D,G,C)
            if G > 0:
                item = (C,G,n,t,d)
                if lo is None or C*lo[1] < lo[0]*G:
                    lo = item
                if hi is None or C*hi[1] > hi[0]*G:
                    hi = item
    print("m",m,"sign counts (-,0,+): D",ds,"G",gs,"C",cs,flush=True)
    for label,item in (("min C/G",lo),("max C/G",hi)):
        if item is not None:
            c,g,n,t,d = item
            a = [v-(R[m-1][i] if i<m-1 else 0) for i,v in enumerate(F[m-1])]
            b = [v-(R[m][i] if i<m else 0) for i,v in enumerate(F[m])]
            assert c == coeff(a,F[n+1],t)-coeff(b,F[n],t)
            print(label,"(n,t,d)",(n,t,d),"(floor,scale)",ratio_bin(c,g))
    v,n,t,d = least
    print("min D at (n,t,d)",(n,t,d),"decimal digits",len(str(abs(v))))
    if firstneg is not None:
        print("COUNTEREXAMPLE (m,n,t,d,D,G,C)",firstneg)
    print(flush=True)
```
