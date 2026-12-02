```python
from functools import cache
from math import comb, prod

@cache
def G(q,n,t):
    if not 0 <= t <= n: return 0
    if t == 0 or t == n: return 1
    return G(q,n-1,t-1) + q**t*G(q,n-1,t)

def kernel_gamma(q,n,r,A):
    # Rank-compressed incidence matrices: Z[i,j] is the number of
    # rank-j extensions of a fixed rank-i flat, including the unique top.
    Z = [[0]*(r+1) for _ in range(r+1)]
    for i in range(r+1):
        for j in range(i,r+1):
            Z[i][j] = (1 if i == j or j == r else
                       A[j] if i == 0 else G(q,n-i,j-i))
    M = [[0]*(r+1) for _ in range(r+1)]
    for i in range(r+1):
        M[i][i] = 1
        for j in range(i+1,r+1):
            M[i][j] = -sum(M[i][l]*Z[l][j] for l in range(i,j))
    m = (r-1)//2
    H = [[0]*(m+1) for _ in range(r+1)]
    H[r][0] = 1
    for i in reversed(range(r)):
        for j in range(i+1,r+1):
            # Divide (-1)^(j-i) (M^rev Z)[i,j] by x-1.
            b = 0
            for h in range(min(j-i,m+1)):
                b -= (-1)**(j-i)*M[i][i+h]*Z[i+h][j]
                for k in range(m-h+1):
                    H[i][h+k] += b*H[j][k]
    g = []
    for h,v in enumerate(H[0]):
        g.append(v-sum(a*comb(r-1-2*j,h-j) for j,a in enumerate(g)))
    return tuple(g)

def discriminant(g):
    if len(g)==3:
        a,b,c=g
        return b*b-4*a*c
    a,b,c,d=g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def example(q,n,r,s=None,k=None):
    if k is None:
        A = [1]+[G(q,n,t)-G(q,s,t) for t in range(1,r)]
    else:
        A = [1]+[sum((-1)**j*comb(k,j)*G(q,7-j,t)
                     for j in range(8-t)) for t in range(1,r)]
    g = kernel_gamma(q,n,r,A)
    print("kernel example (q,n,r,s,k), Gamma, discriminant:",
          (q,n,r,s,k),g,discriminant(g))
    if k is not None:
        print("125 Gamma(-2p/5), Gamma(-p):",
              sum(a*(-2*q)**i*5**(3-i) for i,a in enumerate(g)),
              sum(a*(-q)**i for i,a in enumerate(g)))
for args in ((2,7,6,5),(2,7,7,3),(11,7,7,None,10)):
    example(*args)

def newton(a):
    out=[]
    while a:
        out.append(a[0])
        a=[y-x for x,y in zip(a,a[1:])]
    return out

@cache
def W(q):
    d=[1]
    for j in range(1,6): d.append(d[-1]*(q**j-1))
    w={}
    for mask in range(32):
        ranks=tuple(i for i in range(1,6) if mask>>(i-1)&1)
        key=(ranks[0],ranks[-1]) if ranks else (0,0)
        row=w.setdefault(key,[0]*3)
        den=prod(d[b-a] for a,b in zip((0,)+ranks,ranks))
        factor,rem=divmod(d[-1],den)
        assert not rem
        for S in range(16):
            if S&(S<<1) or S&mask: continue
            row[S.bit_count()]+=factor*(-1)**((31^S^mask).bit_count())
    return w

def scaled(q,u,v,s):
    X=[q**(6-i)*u*v-1 for i in range(5)]
    Y=([q**(5-i)*u-1 for i in range(5)] if s is None else
       [q**(s-i)-1 if i<=s else 0 for i in range(5)])
    g=list(W(q)[0,0])
    for (t,m),w in W(q).items():
        if t:
            h=(prod(X[:t])-prod(Y[:t]))*prod(X[t:m])
            for i in range(3): g[i]+=h*w[i]
    return g

for q in (2,3,4,7):
    for n in (6,7,9,13):
        for s in range(n):
            args=(q**(n-6),1,s) if s<5 else (q**(s-5),q**(n-s-1),None)
            A=[1]+[G(q,n,t)-G(q,s,t) for t in range(1,6)]
            d5=prod(q**j-1 for j in range(1,6))
            assert scaled(q,*args)==[d5*x for x in kernel_gamma(q,n,6,A)]

# Try a simpler uniform sign certificate for the quadratic. Compute
# minus the homogenized value at z=-N/D in the integer Newton basis.
for label,ND,degree in [
    ("(q-1)/2",lambda q:(q-1,2),32),
    ("q/2",lambda q:(q,2),32),
    ("q^2/(2(q+1))",lambda q:(q*q,2*(q+1)),34),
]:
    summaries=[]
    for s in (0,1,2,3,4,None):
        layers=[]
        for q in range(2,degree+3):
            N,D=ND(q)
            slab=[]
            for u in range(1,7):
                row=[]
                for v in range(1,7 if s is None else 2):
                    a,b,c=scaled(q,u,v,s)
                    row.append(N*D*b-D*D*a-N*N*c)
                slab.append(newton(row))
            layers.append([v for col in zip(*slab) for v in newton(list(col))])
        C=[v for col in zip(*layers) for v in newton(list(col))]
        summaries.append((s,len(C),sum(x>0 for x in C),sum(x<0 for x in C),C[0]))
    print("rank 6 test -z=",label,"(s, total, positive, negative, constant):",summaries)
    if all(row[3]==0 and row[4]>0 for row in summaries):
        break
```
