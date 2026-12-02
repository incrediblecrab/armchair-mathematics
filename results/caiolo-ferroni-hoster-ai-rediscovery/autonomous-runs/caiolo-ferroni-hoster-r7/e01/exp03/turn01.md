```python
from math import prod
from collections import Counter

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b - 4*a*c
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def pencil(A, B):
    def val(w):
        return disc([a+w*b for a,b in zip(A,B)])
    c0, cm = disc(A), disc(B)
    if len(A) == 3:
        return [c0, val(1)-c0-cm, cm]
    u,v = val(1),val(-1)
    c2 = (u+v)//2-c0-cm
    s = (u-v)//2
    c3 = ((val(2)-c0-4*c2-16*cm)//2-s)//3
    return [c0,s-c3,c2,c3,cm]

def flag_setup(r,p):
    k = r-1
    D = [1]
    for j in range(1,k+1):
        D.append(D[-1]*(p**j-1))
    terms = []
    for T in range(1,1<<k):
        ranks = [j for j in range(1,r) if T>>(j-1)&1]
        den = prod(D[j-i] for i,j in zip([0]+ranks,ranks))
        assert D[k] % den == 0
        terms.append((ranks[0],ranks[-1],D[k]//den))
    stable = [s for s in range(1<<(k-1)) if not (s & (s<<1))]
    def gamma(Z,h):
        # Z=p^(n-r); D[k] clears the flag denominators for symbolic Z.
        xp = [[Z*p**(r-e-i)-1 for i in range(k)] for e in range(3)]
        first = [0]+[prod(xp[0][:j])-(p+1-h)*prod(xp[1][:j])
                     +(p-h)*prod(xp[2][:j]) for j in range(1,r)]
        tails = {(i,j):prod(xp[0][i:j]) for i in range(1,r) for j in range(i,r)}
        f = [D[k]]+[first[i]*tails[i,j]*c for i,j,c in terms]
        for j in range(k):
            bit = 1<<j
            for T in range(1<<k):
                if T & bit:
                    f[T] -= f[T^bit]
        g = [0]*(1+k//2)
        for s in stable:
            g[s.bit_count()] += f[((1<<k)-1)^s]
        return g
    return gamma,D[k]

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

for r in (6,7):
    m = 2 if r==6 else 4
    k = r-1
    for p,Z,h in [(2,1,2),(3,1,2),(3,1,3),(5,1,4)]+([(3,3,2)] if r==7 else []):
        gamma,D = flag_setup(r,p)
        g = gamma(Z,h)
        assert all(v%D==0 for v in g)
        g = [v//D for v in g]
        print("sample (r,p,Z,h), gamma, disc:", (r,p,Z,h),g,disc(g))

    # Certify the unbounded parameters by Newton forward differences.
    # D[k]/prod(D[gap]) is a polynomial (Gaussian multinomial times
    # D[k]/D[last]). Numerator products have total p-degree <= sum(2..r)+1.
    degp = m*(k*(k+1)//2 + sum(range(2,r+1)) + 1)
    degZ = 0 if r==6 else m*k
    columns = [[[] for j in range(degZ+1)] for i in range(m+1)]
    for p in range(2,2+degp+1):
        gamma,D = flag_setup(r,p)
        rows = []
        for Z in range(1,1+degZ+1):
            A = gamma(Z,2)
            if r==6:
                B = [v-u for u,v in zip(A,gamma(Z,3))]
                # Ordinary expansion in w=h-2: nonnegative coefficients
                # would prove the minimum over admissible h occurs at 2.
            else:
                B = gamma(Z,p)
                # Homogeneous endpoint pencil A+w*B covers 2<=h<=p.
            rows.append(pencil(A,B))
        for i,col in enumerate(zip(*rows)):
            for j,a in enumerate(differences(list(col))):
                columns[i][j].append(a)
    for i,group in enumerate(columns):
        signs = Counter()
        firstneg = None
        for j,col in enumerate(group):
            for l,a in enumerate(differences(col)):
                signs[(a>0)-(a<0)] += 1
                if a<0 and firstneg is None:
                    firstneg = (l,j,a.bit_length())
        print("r, pencil power, signs of mixed differences, first negative (p-order,Z-order,bits):",
              r,i,dict(signs),firstneg)
    print("degree bounds (p,Z):",degp,degZ,flush=True)
```
