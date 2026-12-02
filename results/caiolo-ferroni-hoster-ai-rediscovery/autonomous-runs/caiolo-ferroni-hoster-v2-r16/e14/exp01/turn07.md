```python
from functools import cache
from itertools import product
from math import comb, factorial, prod
from time import monotonic

# Close the three unresolved rank-six regions. On e=E use
# q=p^E and q^(d-d0)=U^E. On the tail e>=E use q=p^E+t and
# q^(d-d0)=U^E V, where U=p^(d-d0), V=(q/p^E)^(d-d0).
@cache
def gb(v,n,k):
    if not 0 <= k <= n: return 0
    if not k: return 1
    return gb(v,n-1,k-1)+v**k*gb(v,n-1,k)

@cache
def J(g):
    return tuple((-1)**i*comb(g-i,i) for i in range(g//2+1))

@cache
def F(p,q,s,h,l,major):
    r=s+l
    if not r: return (1,)
    out=[0]*(r//2+1)
    for j in range(s+1):
        for b in range(min(h,j)+1):
            N=gb(p,h,b)*sum((1 if major else (-1)**i)*p**comb(i,2)*
                gb(p,h-b,i)*gb(q,s-b-i,j-b-i) for i in range(min(j-b,h-b)+1))
            for k in range(min(l,r-j-1)+1):
                g=r-j-k
                mult=N*gb(p,l,k)*p**((h-b)*k)
                for i,x in enumerate(F(p,q,j,b,k,major)):
                    for t,y in enumerate(J(g)):
                        out[i+t]+=mult*x*(abs(y) if major else (-1)**(g+1)*y)
    return tuple(out)

@cache
def local(p,q,j,b,k,major):
    g=6-j-k
    h=[0,0,0]
    for i,x in enumerate(F(p,q,j,b,k,major)):
        for t,y in enumerate(J(g-1)):
            h[i+t]+=x*(abs(y) if major else (-1)**(g+1)*y)
    return tuple(h)

def parts(p,q,d,n,major):
    for k in range(min(5,n)+1):
        for j in range(min(d,5-k)+1):
            for a in range(j+1):
                # Common positive scale = prod_{i=1}^5 (p^i-1)(q^i-1).
                z=gb(p,a+k,k)*prod(p**i-1 for i in range(a+k+1,6))*prod(q**i-1 for i in range(j-a+1,6))
                S=[0,0,0]
                for b in range(a+1):
                    v=z*p**(comb(a-b,2)+(d-b)*k)*gb(p,a,b)
                    if not major: v*=(-1)**(a-b)
                    for i,c in enumerate(local(p,q,j,b,k,major)): S[i]+=v*c
                yield j,k,a,S

Emax=5
def normbound(d,n):
    p,q=3,3**Emax+1
    M=0
    for j,k,a,S in parts(p,q,d,n,True):
        v=(2**k*prod(p**(n-i)-1 for i in range(k))*
           prod(2*p**(d-i)-1 for i in range(a))*
           prod(2**(Emax+1)*q**(d-i)-1 for i in range(a,j)))
        M+=v*max(S)
    return M

regions=[(4,2,False),(5,1,False),(6,1,True)]
M=max(normbound(d,n) for d,n,_ in regions)
width=(20*M*M).bit_length()+2
P=2+(1<<width)
print("gamma l1 bound",M,"digit width",width,flush=True)

@cache
def factors(v,d,a,b):
    f=(1,)
    for i in range(a,b):
        f=tuple(y*v**(d-i)-x for x,y in zip(f+(0,), (0,)+f))
    return f

def gamma(p,q,d,n,free):
    # Raw monomials U^i Y^h, Y=q^(d-d0). Codimension is fixed.
    raw={}
    for j,k,a,S in parts(p,q,d,n,False):
        z=prod(p**(n-i)-1 for i in range(k))
        for i,x in enumerate(factors(p,d,0,a)):
            for h,y in enumerate(factors(q,d,a,j)):
                key=(i+k,h) if free else (0,0)
                T=raw.setdefault(key,[0,0,0])
                for u in range(3): T[u]+=x*y*z*S[u]
    return raw

def forms(G):
    out={}
    keys=list(G)
    for i,(u,v) in enumerate(keys):
        a,b,c=G[u,v]
        for j in range(i+1):
            s,t=keys[j]
            A,B,C=G[s,t]
            if j==i:
                b2,ac=b*b,a*c
            else:
                b2,ac=2*b*B,a*C+A*c
            w=out.setdefault((u+s,v+t),[0,0])
            w[0]+=b2-4*ac
            w[1]+=3*b2-16*ac
    return out

@cache
def highmask(n):
    return ((1<<(width*n))-1)//((1<<width)-1) << (width-1)
def nonnegative(x):
    return x>=0 and not(x & highmask((x.bit_length()+width-1)//width))

def newton(ds):
    c=[]
    while ds:
        z,r=divmod(ds[0],factorial(len(c)))
        assert not r
        c.append(z)
        ds=[b-a for a,b in zip(ds,ds[1:])]
    return c

@cache
def packing(E):
    return tuple((i*width,comb(E,i)*2**(E-i)) for i in range(E+1))
def timesPE(x,E):
    return sum((c*x)<<s for s,c in packing(E))

def translate(c,E):
    h=[c[-1]]
    for i in range(len(c)-2,-1,-1):
        h=[timesPE(x,E)-i*x+y for x,y in zip(h+[0],[c[i]]+h)]
    return h

def certify(rows,E,point):
    vals={}
    for (i,h),pair in rows.items():
        for u in range(i+E*h+1):
            for v in range(1 if point else h+1):
                z=comb(i+E*h,u)*comb(h,v)
                out=vals.setdefault((u,v),[[0]*(1 if point else len(pair[0])) for _ in range(2)])
                for l in range(2):
                    for k in range(len(out[l])):
                        out[l][k]+=z*pair[l][k]
    bad=[0,0]
    slots=0
    for pair in vals.values():
        slots+=len(pair[0])
        for l in range(2):
            bad[l]+=sum(not nonnegative(x) for x in pair[l])
    return slots,bad

start=monotonic()
for d,n,free in regions:
    deg=2*max(15-comb(j-a+1,2)+sum(d-i for i in range(a,j))+comb(j,2)
              for k in range(min(n,5)+1) for j in range(min(d,5-k)+1) for a in range(j+1))
    Q=[forms(gamma(P,q,d,n,free)) for q in range(deg+1)]
    coeff={key:[newton([g[key][l] for g in Q]) for l in range(2)] for key in Q[0]}
    for E in range(2,Emax+1):
        rows={key:[translate(c,E) for c in pair] for key,pair in coeff.items()}
        pt=certify(rows,E,True)
        tail=certify(rows,E,False)
        atbase=gamma(2,2**E,d,n,free)
        a,b,c=(sum(v[l] for v in atbase.values()) for l in range(3))
        scale=prod((2**i-1)*((2**E)**i-1) for i in range(1,6))
        assert not any(v%scale for v in (a,b,c))
        a,b,c=a//scale,b//scale,c//scale
        print("d0,n,free,E",(d,n,free,E),"point (slots,bad for Delta,strong)",pt,
              "tail",tail,"base gamma",(a,b,c),"Delta",b*b-4*a*c,
              "seconds",round(monotonic()-start,1),flush=True)
        if tail[1]==[0,0]: break
    if monotonic()-start>235: break
```
