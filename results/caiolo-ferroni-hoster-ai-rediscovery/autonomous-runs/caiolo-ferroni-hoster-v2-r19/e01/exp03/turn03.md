```python
from functools import cache
from math import comb, prod

# Look for a single negative argument separating the roots for every m.
# Because Gamma is affine in m, it suffices to certify both endpoints.
@cache
def weights(T):
    return tuple(sum((-1)**(5-S.bit_count()-T.bit_count())
                     for S in range(16)
                     if S.bit_count()==j and not (S & (S<<1)) and not (S&T))
                 for j in range(3))

@cache
def gauss(p,n,k):
    if k==0 or k==n:
        return 1
    return gauss(p,n-1,k-1)+p**k*gauss(p,n-1,k)

@cache
def flag_rows(p,D):
    K = 6-D
    rows = {}
    def visit(r,d,k,T,seen,count):
        w = weights(T)
        key = (d,k,seen)
        row = rows.setdefault(key,[0]*3)
        for j in range(3):
            row[j] += count*w[j]
        for s in range(r+1,6):
            for e in range(max(1,d),min(s,D)+1):
                h = s-e
                if k<=h<=K:
                    visit(s,e,h,T | (1<<(s-1)),seen | (1<<e),
                          count*gauss(p,h,k)*p**(d*(h-k)))
    visit(0,0,0,0,0,1)
    return rows

@cache
def endpoints(p,D,t):
    K = 6-D
    ans = []
    for m in (2,p+int(D==2)):
        g = [0]*3
        for (d,k,seen),row in flag_rows(p,D).items():
            f = (t*p**(K-k))**d * prod(t*p**(K-i)-1 for i in range(k))
            f *= prod(p**i-1 for i in range(k+1,K+1))
            if D==2:
                n = m if seen & 2 else 1
            else:
                n = [1,p+m,p*m+2,2*p*m+p+m][(seen>>1)&3]
            for j in range(3):
                g[j] += f*n*row[j]
        ans.append(tuple(g))
    return ans

def differences(v):
    a = list(v)
    out = []
    while a:
        out.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return out

def negvalue(p,g,a,b,v):
    u = a*p+b
    return -v*v*g[0]+v*u*g[1]-u*u*g[2]

for a,b,v in [(1,-1,2),(1,0,3),(1,0,2),(2,0,5),(1,0,4),(1,1,3),
              (1,-1,3),(2,-1,5),(3,0,7)]:
    summaries = []
    for D in (2,3):
        nt = 6 if D==2 else 1
        for side in (0,1):
            tab = [differences(negvalue(p,endpoints(p,D,t)[side],a,b,v)
                               for t in range(1,nt+1)) for p in range(2,36)]
            C = {(i,j):h for j in range(nt)
                 for i,h in enumerate(differences(row[j] for row in tab))}
            checkp,checkt = 41,(11 if D==2 else 1)
            assert sum(h*comb(checkp-2,i)*comb(checkt-1,j)
                       for (i,j),h in C.items()) == negvalue(
                           checkp,endpoints(checkp,D,checkt)[side],a,b,v)
            summaries.append((D,side,C[0,0],sum(h<0 for h in C.values()),
                              sum(h!=0 for h in C.values()),
                              max(i for (i,j),h in C.items() if h),
                              max(j for (i,j),h in C.items() if h)))
    print("z=-(a*p+b)/v", (a,b,v), "strict certificate",
          all(origin>0 and neg==0 for _,_,origin,neg,*_ in summaries))
    if all(origin>0 and neg==0 for _,_,origin,neg,*_ in summaries):
        print("(D,side,origin,negative count,nonzero count,p-degree,t-degree):",summaries)
```
