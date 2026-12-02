```python
from functools import cache
from itertools import product
from math import comb, factorial

@cache
def gb(n, k, q):
    if k == 0 or k == n:
        return 1
    return gb(n-1, k-1, q) + q**k * gb(n-1, k, q)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b - 4*a*c
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def counter(h, a, b, r, delete):
    top = (h,a-h,b-h)
    types = sorted((p for p in product(*(range(n+1) for n in top))
                    if sum(p)<r and not (delete and p==(1,0,0))),
                   key=lambda p:(sum(p),p)) + [top]
    ranks = list(map(sum,types[:-1])) + [r]
    links = [[(j,w,u,v) for j,(w,u,v) in enumerate(types[:i+1])
              if w<=W and u<=U and v<=V]
             for i,(W,U,V) in enumerate(types)]
    def gamma(q,s,check=False):
        if h==2:
            s=q
        flags,Z = [],[]
        for i,(W,U,V) in enumerate(types):
            f={0:1}
            row=[0]*(i+1)
            for j,w,u,v in links[i]:
                n=gb(W,w,q)*gb(U,u,q)*gb(V,v,s)*q**((W-w)*u)*s**((W-w)*v)
                row[j]=n
                if 0<j<i:
                    bit=1<<(ranks[j]-1)
                    for m,c in flags[j].items():
                        f[m|bit]=f.get(m|bit,0)+n*c
            flags.append(f)
            Z.append(row)
        full=(1<<(r-1))-1
        beta=[flags[-1].get(i,0) for i in range(full+1)]
        for j in range(r-1):
            bit=1<<j
            for i in range(full+1):
                if i&bit:
                    beta[i]-=beta[i^bit]
        g=[0]*((r-1)//2+1)
        for m in range(1<<(r-2)):
            if not (m & (m<<1)):
                g[m.bit_count()]+=beta[full^m]

        if check:
            # Z[i,j] counts j-flats below a fixed i-flat. Matrix multiplication
            # composes these multiplicities in reverse incidence-algebra order.
            N=len(types)
            mu=[[0]*N for _ in types]
            for i in range(N):
                mu[i][i]=1
                for j in range(i):
                    mu[i][j]=-sum(Z[i][k]*mu[k][j] for k in range(j,i))
            for x in range(2,2+r):
                H=[1]
                for i in range(1,N):
                    total=0
                    for j in range(i):
                        revchi=sum(Z[i][k]*mu[k][j]*x**(ranks[k]-ranks[j])
                                   for k in range(j,i+1))
                        v,rem=divmod((-1)**(ranks[i]-ranks[j])*revchi,x-1)
                        assert rem==0
                        total+=v*H[j]
                    H.append(total)
                assert H[-1]==sum(c*x**j*(1+x)**(r-1-2*j) for j,c in enumerate(g))
        return g
    return gamma

def differences(values):
    out=[]
    while values:
        out.append(values[0])
        values=[b-a for a,b in zip(values,values[1:])]
    return out

def powers(values):
    # Recover monomial coefficients in the offset from 2, using Newton's formula.
    d=differences(values)
    p=[]
    for j in reversed(range(len(d))):
        c,rem=divmod(d[j],factorial(j))
        assert not rem
        p=[c]+p
        for k in range(len(p)-1):
            p[k]-=j*p[k+1]
    return p

def transform(grid,f):
    return [f(col) for col in zip(*(f(row) for row in grid))]

def stats(values):
    return (sum(v>0 for v in values),sum(v<0 for v in values),
            min((v for v in values if v),default=0))

cases=[
    ("point 3,4",1,3,4,6,False),
    ("point 4,4",1,4,4,7,False),
    ("point 4,4 truncation",1,4,4,6,False),
    ("point 4,4 deletion",1,4,4,7,True),
    ("line 5,5 truncation",2,5,5,7,False)]
for name,h,a,b,r,delete in cases:
    gamma=counter(h,a,b,r,delete)
    g=gamma(2,2,True)
    print(name,"G coefficients at (2,2):",g,"discriminant:",disc(g),flush=True)

    # In a projected chain, a step m -> n contributes degree at most m(n-m)
    # <= C(n,2)-C(m,2). Thus every flag has separate degree bounds C(a,2),
    # C(b,2); on the shared line the two bounds add. Discriminant degrees
    # are at most twice these bounds for a quadratic, four times for a cubic.
    mult=2 if len(g)==3 else 4
    A,B=mult*comb(a,2),mult*comb(b,2)
    if h==2:
        A,B=A+B,0
    grid=[[disc(gamma(2+i,2+j)) for j in range(B+1)] for i in range(A+1)]
    power=transform(grid,powers)  # power[j][i] multiplies (q-2)^i (s-2)^j
    newton=transform(grid,differences)
    print("s=2 (or shared line), shifted monomials (+,-,least nonzero):",
          stats(power[0]))
    print("whole orthant (+,-,least nonzero): monomials",
          stats([v for row in power for v in row]),"binomial basis",
          stats([v for row in newton for v in row]),flush=True)
    if h==1 and any(v<0 for row in power for v in row):
        for swap in (False,True):
            # Two sectors: substitute q-2=(s-2)+t, then interchange q,s.
            sector={}
            for j,row in enumerate(power):
                for i,c in enumerate(row):
                    m,n=(j,i) if swap else (i,j)
                    for k in range(m+1):
                        key=(k,m+n-k)
                        sector[key]=sector.get(key,0)+c*comb(m,k)
            print("sector",swap,stats(list(sector.values())),flush=True)
    for k in ((1,2,3,4,8) if h==1 else (1,)):
        field_orders=(2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,125,256)
        bad=[q for q in field_orders if disc(gamma(q,q**k))<0]
        if bad:
            q=bad[0]
            witness=gamma(q,q**k,True)
            print("WITNESS",name,q,q**k,witness,disc(witness),flush=True)
```
