```python
from math import comb, factorial
from fractions import Fraction as Q
from functools import cache

@cache
def pole(n,A,B):
    M = max(A,B)
    if n < 0 or M == 0:
        return int(n == 0)
    d = abs(A-B)
    z = sum(comb(d,j)*comb((n-j)//2+M-1,M-1)
            for j in range(n%2,min(d,n)+1,2))
    return -z if B>A and n%2 else z

@cache
def basis(k,e,m):
    return sum((-1)**j*comb(2*e,j)*comb(2*k-2*e,m-j)
               for j in range(max(0,m-2*k+2*e),min(2*e,m)+1))

@cache
def groups(p,r):
    s = r%2
    k = 4+s
    scale = factorial(k)**2
    out = []
    for a in range(1,k+1):
        h,l = p+1-2*a,k-a
        diag = [0]*(k+1)
        for b in range(a+1):
            A,B = 2*(a-b),2*b
            pre = (-1)**b*comb(a,b)*comb(p-a,a-1)*pole(p-a,A,B)
            if not l:
                diag[b] += scale//a*pre*pole(r,A,B)
                continue
            fac = scale//(a*l)*comb(p+r-k-a,l-1)*pre
            for c in range(l+1):
                e = b+c
                U,V = 2*(k-e),2*e
                diag[e] += fac*(-1)**c*comb(l,c)*(
                    h*pole(r-l,U,V)+A*pole(r-l-1,U+1,V)
                    - B*pole(r-l-1,U,V+1))
        row = []
        for j in range(5):
            n = sum(v*basis(k,e,2*j+s) for e,v in enumerate(diag))
            z,rem = divmod(n,scale*4**k)
            assert rem == 0
            row.append(z)
        assert row == row[::-1]
        A,B,C = row[0], row[1]-4*row[0], row[2]-2*row[1]+2*row[0]
        out.append((A,B,C))
    return out

def diffs(x):
    x = list(x)
    while x:
        yield x[0]
        x = [b-a for a,b in zip(x,x[1:])]

def newton(k,s,d,func):
    rows = [list(diffs(func(2*k+2*i,2*k+s+2*j) for j in range(d+1)))
            for i in range(d+1)]
    return {(i,j):v for j,col in enumerate(zip(*rows))
            for i,v in enumerate(diffs(col)) if v}

def top(n,i,j):
    return Q(n,2**(i+j)*factorial(i)*factorial(j))

def face(poly,beta):
    w = max(i+beta*j for i,j in poly)
    return w,{j:top(n,i,j) for (i,j),n in poly.items() if i+beta*j==w}

for s in (0,1):
    k = 4+s
    d = 3*k-2
    C = 20 if s else 36
    shapes = [Q(2**(2*j+s+1)*comb(k,2*j+s),4**k) for j in range(3)]
    masses = []
    for a in range(1,k+1):
        u,v = 3*a-2,3*k-a-1
        K = Q(2*a,factorial(a)*factorial(2*a-1)*factorial(k-a)*factorial(2*k))
        for j in range(3):
            poly = newton(k,s,d,lambda p,r: groups(p,r)[a-1][j])
            assert all(y<=v and x+y<=u+v for x,y in poly)
            assert top(poly[u,v],u,v)==K*shapes[j]
        masses.append(K)
    print("s",s,"all group Newton supports and corner coefficients certified;",
          "g/W =",*[str(x) for x in shapes],"K =",*[str(x) for x in masses])

    @cache
    def totals(p,r):
        return tuple(map(sum,zip(*groups(p,r))))

    def margin(p,r):
        a,b,c = totals(p,r)
        return b*b-C*a*c

    gm = newton(k,s,d,lambda p,r:totals(p,r)[1])
    mm = newton(k,s,2*d,margin)
    assert min(mm.values())>0
    for beta in (2,3,4):
        dg,G = face(gm,beta)
        dm,M = face(mm,beta)
        # 4/C - 4*g0*g2/g1^2 ~ p^(-order) * (4/C)*M(lambda)/G(lambda)^2.
        assert min(M.values())>0 and min(G.values())>0
        print("s,beta",s,beta,"gap order",2*dg-dm,
              "positive leading constant at lambda=1",Q(4,C)*sum(M.values())/sum(G.values())**2,
              "powers of lambda in M and G",sorted(M),sorted(G))
```
