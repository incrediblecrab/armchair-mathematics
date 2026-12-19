```python
from math import prod

p = 17
m = p*p
candidates = [
    ((7,51,52,55,57,62), (-30,3,25,30,75), 57,150,2250),
    ((7,25,51,52,55,57), (-120,5,8,60,80), 55,240,4800),
    ((7,12,16,25,52,57), (-180,-100,-50,-20,-18), 7,900,18000),
    ((0,5,7,25,40,55), (-250,-225,-180,150,300), 25,-4500,675000),
]

def chi(a):
    t = pow(a % p, (p-1)//2, p)
    return -1 if t == p-1 else t

def kernel_line(rows):
    a = [row[:] for row in rows]
    n = len(a[0])
    piv = []
    for j in range(n):
        k = len(piv)
        i = next((i for i in range(k,len(a)) if a[i][j] % p), None)
        if i is None:
            continue
        a[k],a[i] = a[i],a[k]
        inv = pow(a[k][j],-1,m)
        a[k] = [v*inv % m for v in a[k]]
        for i in range(len(a)):
            if i != k and a[i][j]:
                t = a[i][j]
                a[i] = [(u-t*v) % m for u,v in zip(a[i],a[k])]
        piv.append(j)
    assert len(piv) == len(a) == n-1
    j, = set(range(n))-set(piv)
    v = [0]*n
    v[j] = 1
    for i,k in enumerate(piv):
        v[k] = -a[i][j] % m
    assert all(sum(x*y for x,y in zip(row,v)) % m == 0 for row in rows)
    return v

for U,R,h,alpha,K in candidates:
    assert set(R) == {-alpha//(i-h) for i in U if i != h}
    assert all(alpha % (i-h) == 0 for i in U if i != h)
    assert K*K == prod(-r for r in R) and len({r%p for r in R}) == 5
    def f(x):
        return prod(x-r for r in R)
    def fp(x):
        return sum(prod(x-s for s in R if s != r) for r in R)

    assert chi(3) == -1
    N1 = 1 + sum(1+chi(f(a)) for a in range(p))
    N2 = 1 + sum(1+chi(prod((a-r)**2-3*b*b for r in R))
                 for a in range(p) for b in range(p))
    NJ = (N1*N1+N2)//2-p
    assert NJ % 16 == 0
    n = NJ//8  # kills J(F_p), since J(F_p) has four independent 2-torsion classes

    # E=E1+E2, two distinct nonbranch abscissae away from P=(0,K).
    E = []
    for x in range(1,p):
        if chi(f(x)) == 1:
            y = next(y for y in range(m) if (y*y-f(x)) % m == 0)
            E.append((x,y))
            if len(E) == 2:
                break
    if len(E) != 2:
        print("not enough auxiliary points:", U)
        continue

    fc = [1]
    for r in R:
        fc = [((fc[i-1] if i else 0) - r*(fc[i] if i<len(fc) else 0)) % m
              for i in range(len(fc)+1)]
    ser = [K % m]
    for j in range(1,n):
        ser.append(((fc[j] if j<len(fc) else 0)
                    - sum(ser[i]*ser[j-i] for i in range(1,j))) *
                   pow(2*K,-1,m) % m)

    # A(X)+B(X)Y has pole order <= n+4 at O and zeros nP+E.
    mon = [(i,0) for i in range((n+4)//2+1)]
    mon += [(i,1) for i in range((n-1)//2+1)]
    rows = [[(int(i==j) if b==0 else ser[j-i] if i<=j else 0)
             for i,b in mon] for j in range(n)]
    def evaluation(x,y):
        return [pow(x,i,m)*(y if b else 1) % m for i,b in mon]
    rows.extend(evaluation(x,y) for x,y in E)
    coeff = kernel_line(rows)
    def value(x,y):
        return sum(a*b for a,b in zip(coeff,evaluation(x,y))) % m

    # The two residual zeros reduce to the conjugates of E1,E2.
    # Their conjugates E1',E2' satisfy [E'-E]=n[P-O].
    shifts = []
    for x,y in E:
        slope = fp(x)*pow(-2*y,-1,m) % m
        lifts = []
        for d in range(p):
            xx, yy = (x+p*d) % m, (-y+p*d*slope) % m
            assert (yy*yy-f(xx)) % m == 0
            if value(xx,yy) == 0:
                lifts.append(d)
        assert len(lifts) == 1
        shifts.append(lifts[0])

    log = tuple(sum(d*pow(x,j,p)*pow(2*y,-1,p)
                    for d,(x,y) in zip(shifts,E)) % p for j in (0,1))
    print("U",U,"R",R,"(h,alpha,K)",(h,alpha,K),
          "#C17,#C289,#J17,n",(N1,N2,NJ,n),"E mod 289",E,
          "(X(E')-X(E))/17 mod 17",shifts,"log(nD)/17 mod 17",log)
    if log[1] == 0:
        continue
    beta = -log[0]*pow(log[1],-1,p) % p
    const = (h+alpha*beta) % p
    print("annihilator reduction on quintic: (1 +",beta,"X)dX/(2Y)")
    print("annihilator reduction on sextic: (x +",const,")dx/(2y)")
    print("disk values in parameter t=1/x, y/x^3=+1,-1:",
          (-pow(2,-1,p)%p,pow(2,-1,p)))
    print("A(X) coefficients low to high:", [z for z,(_,b) in zip(coeff,mon) if not b])
    print("B(X) coefficients low to high:", [z for z,(_,b) in zip(coeff,mon) if b])
    sq = {j*j%p for j in range(p)}
    ns = (set(range(p))-sq)|{0}
    print("U prefix translate counts:", [
        tuple(sum(all((a+i)%p in S for i in U[:j]) for a in range(p))
              for S in (sq,ns)) for j in range(1,7)])
    break
```
