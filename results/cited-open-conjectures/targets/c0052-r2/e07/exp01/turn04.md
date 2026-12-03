```python
from math import comb, factorial
from fractions import Fraction
from functools import cache

def choose(n, j):
    if n < 0:
        return (-1)**j * comb(j-n-1, j)
    return comb(n, j)

@cache
def pole(n, A, B):
    M, d = max(A,B), abs(A-B)
    # On a parity class this is polynomial in n, including the zero
    # coefficients at -(A+B) < n < 0.
    assert M and n > -A-B
    v = sum(comb(d,j)*choose((n-j)//2+M-1,M-1)
            for j in range(n%2,d+1,2))
    return -v if n%2 and B>A else v

@cache
def change(k,e,m):
    return sum((-1)**j*comb(2*e,j)*comb(2*k-2*e,m-j)
               for j in range(max(0,m-2*k+2*e),min(m,2*e)+1))

@cache
def gamma(p,r):
    s=r%2
    k=4+s
    scale=factorial(k)**2
    diag=[0]*(k+1)
    for a in range(1,k+1):
        h,l=p+1-2*a,k-a
        for b in range(a+1):
            A,B=2*(a-b),2*b
            pre=(-1)**b*comb(a,b)*choose(p-a,a-1)*pole(p-a,A,B)
            if not pre:
                continue
            assert h>=0
            if l==0:
                diag[b] += scale//a*pre*pole(r,A,B)
                continue
            fac=scale//(a*l)*choose(p+r-k-a,l-1)*pre
            for c in range(l+1):
                e=b+c
                U,V=2*(k-e),2*e
                diag[e] += fac*(-1)**c*comb(l,c)*(
                    h*pole(r-l,U,V)+A*pole(r-l-1,U+1,V)
                    -B*pole(r-l-1,U,V+1))
    row=[]
    for j in range(5):
        n=sum(v*change(k,e,2*j+s) for e,v in enumerate(diag))
        q,rem=divmod(n,scale*4**k)
        assert not rem
        row.append(q)
    a,b,c,d,e=row
    assert (a,b)==(e,d)
    return a,b-4*a,c-2*b+2*a

def diffs(xs):
    xs=list(xs)
    while xs:
        yield xs[0]
        xs=[y-x for x,y in zip(xs,xs[1:])]

def table(s,d,f):
    rows=[list(diffs(f(*gamma(2+2*i,2-s+2*j)) for j in range(d+1)))
          for i in range(d+1)]
    return {(i,j):v for j,col in enumerate(zip(*rows))
            for i,v in enumerate(diffs(col)) if v}

def checkfaces(T):
    def maxw(b):
        return max(i+b*j for i,j in T)
    def face(b):
        return [(i,j) for i,j in T if i+b*j==maxw(b)]
    L,=face(2)
    R,=face(4)
    whole=(sum(L)==maxw(1) and L in face(3) and R in face(3)
           and R[1]==max(j for i,j in T))
    print("extreme exponents for beta=2,4",L,R,
          "same extremes throughout (1,3) and (3,infty):",whole)
    def coeff(i,j):
        return Fraction(T[i,j],2**(i+j)*factorial(i)*factorial(j))
    return [(x,coeff(*x)) for x in (L,R)]

for s in (0,1):
    k=4+s
    b=3*k-2
    C=36 if s==0 else 20
    tables=[]
    for name,d,f in [
        ("g0",b,lambda a,b,c:a),("g1",b,lambda a,b,c:b),
        ("g2",b,lambda a,b,c:c),
        ("separator",b,lambda a,b,c:4*b-16*a-c),
        ("strong margin",2*b,lambda a,b,c:b*b-C*a*c)
    ]:
        T=table(s,d,f)
        tables.append(T)
        first=min(i+j for i,j in T)
        print(s,name,"(negative,positive,total slots)",
              (sum(x<0 for x in T.values()),sum(x>0 for x in T.values()),(d+1)**2),
              "first antidiagonal",
              [(i,first-i,T.get((i,first-i),0)) for i in range(first+1)])
    G=checkfaces(tables[1])
    M=checkfaces(tables[-1])
    for ((i,j),g),((u,v),m) in zip(G,M):
        print("gap ~",Fraction(4,C)*m/g**2,"* lambda^",v-2*j,
              "* p^(",u-2*i,"+",v-2*j,"beta )")
```
