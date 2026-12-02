```python
from functools import cache
from math import comb

# Certify whole parameter ranges, not just individual field orders.
# Put q=2+s, Q=2+s+t. Test coefficientwise positivity of g_i and
# g_i^2-4*g_{i-1}*g_{i+1} in Z[s,t] using bounded Kronecker packing.
def certificate(a,b):
    A,B = a-2,b-2
    r = a+b-2
    ad,bd = (0,0,1,2),(0,1,1,2)
    allowed = ((0,1,2,3),(1,3),(2,3),(3,))
    states = sorted(((u+v+bd[T],u,v,T) for T in range(4)
                     for u in range(A+1) for v in range(B+1)
                     if T!=1 or v>0), reverse=True)

    def compute(q,Q,bounding):
        @cache
        def gauss(n,k,p):
            if k==0 or k==n:
                return 1
            return gauss(n-1,k-1,p) + p**k*gauss(n-1,k,p)

        @cache
        def lift(n,u,U,t,p):
            return gauss(n-u,U-u,p)*p**((2-t)*(U-u))

        H=[1 if bounding else [1]]
        for i,(rank,u,v,t) in enumerate(states[1:],1):
            c=r-rank
            if bounding:
                L=c
            else:
                h=[0]*(c+1)
                h[0]=(-1)**(c+1)
            for j in range(1,i):
                R,U,V,T=states[j]
                if not (R>rank and U>=u and V>=v and T in allowed[t]):
                    continue
                d=R-rank
                dirs=(Q-q if T==1 else q+1) if t==0 and T in (1,2) else 1
                n=dirs*lift(A,u,U,ad[T],q)*lift(B,v,V,bd[T],Q)
                if bounding:
                    L+=n*(d+1)*H[j]
                else:
                    scale=n if d%2 else -n
                    for k,vv in enumerate(H[j]):
                        w=scale*vv
                        h[k]+=w
                        h[k+d+1]-=w
            if bounding:
                H.append(L)
            else:
                for k in range(1,c):
                    h[k]+=h[k-1]
                H.append(h[:c])
        g=[]
        for k in range((r-1)//2+1):
            v=sum(comb(r-1-2*i,k-i)*g[i] for i in range(k))
            g.append(H[-1]+v if bounding else H[-1][k]-v)
        return g

    # Along a chain the projected Gaussian counts contribute degree <= C(A,2),
    # lifts contribute <= 2A, likewise on B, and directions contribute <= 1.
    D=comb(A,2)+2*A+comb(B,2)+2*B+1
    stride=2*D+1
    # All multiplicities have nonnegative (s,t)-coefficients. At s=t=1
    # the unsigned recurrence bounds the coefficient l1 norm of each g.
    bound=max(compute(3,4,True))
    bits=(5*bound**2).bit_length()+2
    base=1<<bits
    mask=base-1
    g=compute(2+base,2+base+(1<<(bits*stride)),False)
    polys=g+[g[i]**2-4*g[i-1]*g[i+1] for i in range(1,len(g)-1)]
    reference=compute(2,3,False)
    reference += [reference[i]**2-4*reference[i-1]*reference[i+1]
                  for i in range(1,len(g)-1)]
    summaries=[]
    for k,z in enumerate(polys):
        n=neg=at_sample=0
        bad=[]
        constant=None
        degree=0
        pos=0
        while z:
            digit=z & mask
            if digit>=base//2:
                digit-=base
            z=(z-digit)>>bits
            j,i=divmod(pos,stride)
            if pos==0:
                constant=digit
            if digit:
                assert i+j <= (D if k<len(g) else 2*D)
                n+=1
                degree=max(degree,i+j)
                if digit<0:
                    neg+=1
                    if len(bad)<2:
                        bad.append((i,j,digit))
                if i==0:
                    at_sample+=digit
            pos+=1
        assert at_sample==reference[k] and constant>0
        summaries.append((degree,n,neg))
        if bad:
            print("negative coefficients",a,b,k,bad,flush=True)
    print("a,b",a,b,"(degree,nonzero,negative) in order g then inequalities",
          summaries,flush=True)

for r in (7,9):
    for a in range(3,r):
        certificate(a,r+2-a)
```
