```python
from math import comb, factorial, gcd
from time import monotonic

R = 100
start = monotonic()
basis = {n: [comb(n,j) for j in range(n+1)] for n in range(R)}
fac = [factorial(n) for n in range(R+1)]

def gammas(m):
    C, T, out = [1], [[1]], [None]
    for r in range(1, R+1):
        a = 1 + (r-1)*m
        C = [a*v+w for v,w in zip(C+[0], [0]+C)]
        delta = [0]*(r+1)
        for k in range(r-1):
            for i,v in enumerate(T[k]):
                b = C[k]*v
                delta[i+1] += b
                delta[i+r-k] -= b
        s, row = 0, []
        for v in delta[:r]:
            s += v
            row.append(s)
        T.append(row)
        H = row.copy()
        for k in range(r):
            for i,v in enumerate(T[k]):
                H[i] += C[k]*v
        assert H == H[::-1] and H[0] == C[0]
        G = []
        for i in range((r-1)//2+1):
            v = H[i]
            G.append(v)
            for j,b in enumerate(basis[r-1-2*i]):
                H[i+j] -= b*v
        assert not any(H)
        out.append(tuple(G))
    return out

values = [None] + [gammas(m) for m in range(1,R+2)]
assert values[1][7] == (5040,147518,416724,85680)
print("Integer recurrence tables ready",round(monotonic()-start,1),flush=True)

def differences(r):
    a = [values[m][r] for m in range(1,r+2)]
    D = []
    while len(a)>1:
        D.append(a[0])
        a = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(a,a[1:])]
    assert not any(a[0])
    return D

def power_rows(D,M):
    # Return coefficients in z of n! G(M+z,t), using Newton interpolation
    # at m=1,2,...,n+1; degree in m is at most n=r-1 by the chain formula.
    n = len(D)-1
    B = [list(D[n])]
    for h in range(n-1,-1,-1):
        a = M-1-h
        c = fac[n]//fac[h]
        B = [[a*v+c*w for v,w in zip(B[0],D[h])]] + [
            [u+a*v for u,v in zip(lo,hi)] for lo,hi in zip(B,B[1:])
        ] + [B[-1]]
    assert B[0] == [fac[n]*v for v in values[M][n+1]]
    assert [sum(col) for col in zip(*B)] == [fac[n]*v for v in values[M+1][n+1]]
    return B

def separators(rows,r):
    # Check every monomial coefficient in z for a common sign at each
    # separator, with a strict constant term, so this covers every real z>=0.
    d = (r-1)//2
    if not (min(rows[0][0],rows[0][-1])>0 and
            all(min(a[0],a[-1])>=0 for a in rows)):
        return None
    sep, s = [], -1
    for e in range(-r-5,18):
        for j in range(12,24):
            p,q = j << max(e,0), 12 << max(-e,0)
            h = gcd(p,q)
            p,q = p//h,q//h
            w = tuple((-p)**i*q**(d-i) for i in range(d+1))
            if s*sum(a*b for a,b in zip(rows[0],w))<=0:
                continue
            if any(s*sum(a*b for a,b in zip(row,w))<0 for row in rows[1:]):
                continue
            sep.append((-p,q))
            if len(sep)==d-1:
                return sep
            s = -s
    return None

cutoffs, unresolved = {}, []
for r in range(6,R+1):
    D = differences(r)
    for M in (1,3,6):
        B = power_rows(D,M)
        sep = separators(B,r)
        if sep is not None:
            break
    else:
        unresolved.append(r)
        print("No real-ray sign certificate at rank",r,flush=True)
        continue
    for m in range(1,M):
        if separators([values[m][r]],r) is None:
            import sympy as sp
            t = sp.Symbol("t")
            P = sp.Poly.from_list(values[m][r][::-1],t,domain=sp.ZZ)
            iv = P.intervals(sup=0)
            if sum(n for _,n in iv) != P.degree():
                print("CANDIDATE r,m =",r,m,"G ascending =",values[m][r],
                      "all real intervals =",P.intervals(),flush=True)
                raise SystemExit
    cutoffs[r] = M
    if r in (6,8,20,40,60,80,100):
        print("r =",r,"all real m >=",M,"separators =",sep if r<=8 else len(sep),
              "elapsed =",round(monotonic()-start,1),flush=True)
    if r==6:
        print("Coefficients of 4 G(M+z,-1/2), ascending in z:",
              [(4*a[0]-2*a[1]+a[2])//fac[5] for a in B],flush=True)
print("Ranks by certified real-ray threshold:",
      {M:[r for r in cutoffs if cutoffs[r]==M] for M in sorted(set(cutoffs.values()))})
print("All positive integer orders covered at each certified rank. Unresolved:",unresolved)
```
