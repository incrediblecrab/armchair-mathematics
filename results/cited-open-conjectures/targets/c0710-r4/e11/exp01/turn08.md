```python
from math import prod
from itertools import combinations

# The row-7, p=29 expected numerator is 786, not 175. Compare the
# logarithm coordinates themselves, before any normalization or division.
data = [
 ((0,2,13,18,31,53),[(19,7,25,4408,2774),(23,4,62,10649,6256)]),
 ((0,2,13,18,41,53),[(19,5,16,4750,4541),(29,5,147,9686,10875),(31,4,110,23312,19561)]),
 ((0,2,13,27,41,53),[(19,7,36,5909,1178),(23,5,53,10258,9522),(29,5,131,21866,9512),(31,5,67,4123,14012)]),
 ((0,2,13,31,41,53),[(19,4,16,456,399),(23,4,62,1403,3795)]),
 ((0,2,13,18,48,53),[(19,13,42,3667,3515),(29,4,36,203,5945)]),
 ((0,1,12,22,51,53),[(19,4,62,2242,3933),(23,5,21,8947,1495)]),
 ((0,1,22,35,40,53),[(19,5,47,608,6593),(23,5,27,10074,11293),(29,4,124,17574,13166)]),
 ((0,2,13,18,31,52),[(19,5,16,5396,6479)]),
 ((0,2,13,31,46,53),[(19,5,16,1634,6346)]),
 ((0,2,27,38,41,53),[(23,5,85,9683,10925),(29,4,66,4814,16733),(31,5,131,8742,20460)]),
 ((0,1,12,15,51,53),[(23,5,87,9545,2576),(29,5,115,11716,14819),(31,5,111,4867,28303)]),
 ((0,1,12,17,30,51),[(19,4,28,5225,3344),(23,4,60,8027,7498),(31,4,126,26102,27094)]),
 ((0,2,18,27,31,51),[(19,4,33,361,3230),(23,5,59,10350,5819)]),
 ((0,5,22,35,40,53),[(19,4,28,3230,5586),(23,4,62,2369,10971),(29,4,36,7685,7511)]),
 ((0,2,27,31,48,53),[(19,5,40,1140,2451)]),
 ((0,1,12,37,40,52),[(19,5,23,4275,760),(23,4,16,10212,3059),(29,5,109,12963,22620),(31,4,142,17577,11160)])]

class Unsuitable(Exception): pass

def apparatus(S,p):
    m=p**3
    L=prod(S[1:])
    E=[-L//i for i in S[1:]]
    def cf(a,j): return a[j] if 0<=j<len(a) else 0
    def conv(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,s in enumerate(a):
            for j,t in enumerate(b): c[i+j]+=s*t
        return [v%m for v in c]
    def roots(es):
        a=[1]
        for e in es: a=conv(a,[-e,1])
        return a
    F=roots(E)
    def solve(A,b):
        N=len(b)
        for i in range(N):
            j=next((k for k in range(i,N) if A[k][i]%p),None)
            if j is None: raise Unsuitable
            A[i],A[j]=A[j],A[i]
            b[i],b[j]=b[j],b[i]
            iv=pow(A[i][i],-1,m)
            for k in range(i+1,N):
                t=A[k][i]*iv%m
                if t:
                    A[k][i+1:]=[(a-t*c)%m for a,c in zip(A[k][i+1:],A[i][i+1:])]
                    b[k]=(b[k]-t*b[i])%m
        for i in reversed(range(N)):
            b[i]=((b[i]-sum(A[i][j]*b[j] for j in range(i+1,N)))*pow(A[i][i],-1,m))%m
        return b

    def ring(U):
        f,g=U[:2]
        def add(a,b): return ((a[0]+b[0])%m,(a[1]+b[1])%m)
        def sc(a,k): return (a[0]*k%m,a[1]*k%m)
        def mul(a,b):
            t=a[1]*b[1]
            return ((a[0]*b[0]-t*f)%m,(a[1]*b[0]+a[0]*b[1]-t*g)%m)
        def inv(a):
            d=(a[0]*(a[0]-g*a[1])+f*a[1]**2)%m
            if not d%p: raise Unsuitable
            return sc((a[0]-g*a[1],-a[1]),pow(d,-1,m))
        def val(A,x=(0,1)):
            a=(0,0)
            for t in reversed(A): a=add(mul(a,x),(t,0))
            return a
        def tr(a): return (2*a[0]-g*a[1])%m
        return add,sc,mul,inv,val,tr

    def divisor(n,J):
        # Interpolate a function vanishing at nP plus selected branch
        # points. Its residual conjugate pair is a reduced Mumford divisor.
        K=roots([E[j] for j in J])
        k=len(J)
        a=(n+k+2)//2-k
        b=(n+k-3)//2
        y=[L**2%m]
        for i in range(1,n):
            y.append((cf(F,i)-sum(y[j]*y[i-j] for j in range(1,i)))*pow(2*y[0],-1,m)%m)
        r=[]
        for i in range(n):
            r.append((y[i]-sum(K[j]*r[i-j] for j in range(1,min(k,i)+1)))*pow(K[0],-1,m)%m)
        odd=(n+k)%2
        js=range(a+odd,n)
        deg=b+1-odd
        A=[[cf(r,i-t) for t in range(deg)] for i in js]
        rhs=[(-cf(r,i-b) if odd else -int(i==a))%m for i in js]
        assert len(rhs)==deg
        B=solve(A,rhs)+([1] if odd else [])
        br=conv(B,r)
        assert not any(br[a+1:n])
        A=conv(K,[(-cf(br,i))%m for i in range(a+1)])
        c,d=conv(A,A),conv(F,conv(B,B))
        norm=[(cf(c,i)-cf(d,i))%m for i in range(max(len(c),len(d)))]
        assert not any(norm[:n])
        rem=norm[n:]
        U=[0]*3
        assert len(rem)==k+3
        for i in (2,1,0):
            U[i]=rem[k+i]
            for j,t in enumerate(K): rem[i+j]=(rem[i+j]-U[i]*t)%m
        assert not any(rem)
        U=tuple(((-1 if odd else 1)*t)%m for t in U)
        assert U[-1]==1
        _,_,mul,inv,val,_=ring(U)
        V=mul(val(A),inv(val(B)))
        assert mul(V,V)==val(F)
        return U,V

    def compare(h,n,J):
        D,D1=divisor(h,J),divisor(n,J)
        U,V=D
        W,Z=D1
        if any((i-j)%p for a,b in zip(D,D1) for i,j in zip(a,b)): raise Unsuitable
        add,sc,mul,inv,val,tr=ring(U)
        x=(0,1)
        r=x
        for _ in range(2):
            r=add(r,sc(mul(val(W,r),inv(add((W[1],0),sc(r,2)))),-1))
        assert val(W,r)==(0,0)
        delta=add(r,sc(x,-1))
        assert all(t%p==0 for t in delta)
        assert all((u-v)%p==0 for u,v in zip(val(Z,r),V))
        iy=inv(V)
        q=mul(mul(delta,delta),iy)
        fp=val([i*F[i] for i in range(1,6)])
        I=add(mul(delta,iy),sc(mul(mul(q,fp),mul(iy,iy)),-pow(4,-1,m)))
        J1=add(mul(x,I),sc(q,pow(2,-1,m)))
        a,b=tr(I),tr(J1)
        if not (a or b): raise Unsuitable
        assert a%p==b%p==0
        e=2 if a%p**2==b%p**2==0 else 1
        mod=p**(3-e)
        u,v=L*(a//p**e),-(b//p**e)
        uv=((u*pow(v,-1,mod))%mod,1) if v%p else (1,(v*pow(u,-1,mod))%mod)
        return (a,b,mod,uv),D,D1

    def group_order():
        g=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
        def chi(z):
            v=pow(z%p,(p-1)//2,p)
            return v if v!=p-1 else -1
        N1=p+1+sum(chi(prod(a-e for e in E)) for a in range(p))
        N2=p*p+1+sum(chi(prod((a-e)**2-g*b*b for e in E)) for a in range(p) for b in range(p))
        order=(N1*N1+N2)//2-p
        assert order%16==0
        return N1,N2,order
    return compare,group_order

for k,p in ((5,31),(8,23)):
    cmp,bound=apparatus(data[k-1][0],p)
    N1,N2,order=bound()
    step=order//8
    result=None
    for d in range(3):
        for J in combinations(range(5),d):
            for h in range(4,17):
                try:
                    log,D,E=cmp(h,h+step,J)
                except Unsuitable:
                    continue
                result=(J,h,h+step,D,E,log)
                break
            if result: break
        if result: break
    print("previously unresolved row,p; N1,N2,#J,step; J,h,n,divisors,(I,J,precision,(u,v)):",
          k,p,(N1,N2,order,step),result,flush=True)

units=nonunits=0
for k,(S,entries) in enumerate(data,1):
    for p,h,n,I,J in entries:
        cmp,_=apparatus(S,p)
        log,D,E=cmp(h,n,())
        assert log[:2]==(I,J),(k,p,log,I,J)
        v=log[3][1]
        units+=int(bool(v%p))
        nonunits+=int(not v%p)
        if k==7 and p==29:
            print("corrected transcription:",k,p,log,flush=True)
print("independent interpolation, all prior nonzero logarithms matched:",units,"unit,",nonunits,"nonunit")
```
