```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import prod, isqrt
import numpy as np

# Compute (ord_p(D)+2)D in the smooth Mumford chart around 2D mod p^2.
# D=[(0,L^2)-infinity]. No arithmetic on a singular chart over Z/p^2.
def trim(f):
    while f and not f[-1]: f.pop()
    return f

def divmodp(a,b,p):
    a=trim([i%p for i in a]); b=trim([i%p for i in b])
    q=[0]*max(0,len(a)-len(b)+1)
    while a and len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]*pow(b[-1],-1,p)%p
        q[k]=c
        for i,v in enumerate(b): a[k+i]=(a[k+i]-c*v)%p
        trim(a)
    return trim(q),a

def getmodel(T):
    L=prod(T[1:])
    F=[1]
    for i in T[1:]:
        c=L//i
        F=[a*c+b for a,b in zip(F+[0],[0]+F)]
    return L,F

def order_D(F,y,p):
    # Repeated Cantor addition of the single point P. When the divisor
    # already contains P, interpolate the appropriate Taylor coefficient.
    F=[i%p for i in F]
    Z=[y%p]
    for i in (1,2):
        Z.append((F[i]-sum(Z[j]*Z[i-j] for j in range(1,i)))*pow(2*Z[0],-1,p)%p)
    u,v=[1],[]
    for n in range(1,(isqrt(p)+2)**4+1):
        vv=v+[0]*(3-len(v))
        if u[0]==0 and vv[0] != Z[0]:
            assert (vv[0]+Z[0])%p==0
            u=u[1:]; v=divmodp(v,u,p)[1]
        else:
            k=next(i for i,c in enumerate(u) if c)
            c=(Z[k]-vv[k])*pow(u[k],-1,p)%p
            l=trim([(vv[i]+c*u[i])%p for i in range(len(u))])
            u=[0]+u
            if len(u)<=3:
                v=l
            else:
                g=F[:]
                for i,x in enumerate(l):
                    for j,z in enumerate(l): g[i+j]=(g[i+j]-x*z)%p
                u,rem=divmodp(g,u,p); assert not rem
                u=[x*pow(u[-1],-1,p)%p for x in u]
                v=divmodp([-i for i in l],u,p)[1]
        if u==[1]: return n
    raise ArithmeticError("order exceeds Weil bound")

@lru_cache(None)
def disk(T,p):
    assert len({i%p for i in T})==6
    L,F=getmodel(T); y=L*L
    n=order_D(F,y,p); m=n+2; M=p*p
    # f=a+bY in L((m+2)infty) with a zero of order m at P.
    # Its two residual zeros give -(mD). Compute their monic x-polynomial.
    da=(m+2)//2; db=(m-3)//2
    Z=[y%M]; inv=pow(2*y,-1,M)
    for i in range(1,m):
        Z.append(((F[i] if i<len(F) else 0)-sum(Z[j]*Z[i-j] for j in range(1,i)))*inv%M)
    mat=np.array([[Z[i-j] if i>=j else 0 for j in range(db+1)]
                  for i in range(da+1,m)],dtype=np.int64)
    assert mat.shape==(db,db+1)
    piv=[]; r=0
    for j in range(db+1):
        nz=np.flatnonzero(mat[r:,j]%p)
        if not len(nz): continue
        k=r+int(nz[0]); mat[[r,k]]=mat[[k,r]]
        mat[r]=mat[r]*pow(int(mat[r,j]),-1,M)%M
        col=mat[:,j].copy(); col[r]=0
        mat=(mat-col[:,None]*mat[r])%M
        piv.append(j); r+=1
    assert r==db
    free=next(j for j in range(db+1) if j not in piv)
    b=np.zeros(db+1,dtype=np.int64); b[free]=1
    for i,j in enumerate(piv): b[j]=-mat[i,free]%M
    a=-np.convolve(b,Z)[:da+1]%M
    aa=np.convolve(a,a)%M
    bb=np.convolve(np.convolve(b,b)%M,[c%M for c in F])%M
    g=np.zeros(m+3,dtype=np.int64)
    g[:len(aa)]+=aa; g[:len(bb)]-=bb; g%=M
    assert not g[:m].any()
    u0,u1,one=(int(z)*pow(int(g[-1]),-1,M)%M for z in g[m:])
    assert one==1 and u0%p==u1%p==0
    # With basis (1,X)dX/(2Y), the tangent coordinates are
    # -c0 du1-c1 du0, -c0 du0, where 1/(2Y)=c0+c1 X+...
    c0=inv%p; c1=-Z[1]*pow(2*y*y,-1,p)%p
    log=((-c0*(u1//p)-c1*(u0//p))%p,(-c0*(u0//p))%p)
    return n,(u0,u1,1),log

def affine(T,p):
    sq={x*x%p for x in range(1,p)}
    return {t for t in range(p) if len({(t+i)%p in sq for i in T if (t+i)%p})<=1}

S=(0,1,11,13,20,29,30,37,45,48,51,52,56)
H=(0,1,2,5,7,12,15,22,26,35,40,51)
old=(0,1,11,13,30,45)
special=(0,3,8,35)
def norm(T): return tuple(i-T[0] for i in T)
def rev(T): return tuple(T[-1]-i for i in T[::-1])
def contains(U,T):
    return any(all(j+k*i in U for i in V[1:])
               for V in (T,rev(T)) for k in range(1,U[-1]//T[-1]+1) for j in U)

print("reference p=7 (order, monic u low to high, log/order-kernel divided by p)",
      disk(old,7),flush=True)
near=set()
for V in list(combinations(S,12))+[H,rev(H)]:
    for j in range(V[-1]-56,V[0]+57):
        if j in V: continue
        U=norm(tuple(sorted(V+(j,))))
        if not contains(U,special) and not contains(U,old): near.add(U)

# These ranks were bounded by the split descent in turn 4. Include the
# reflected models by the rational isomorphism t -> -t-span(T).
anchors={(0,1,11,13,20,29),(0,1,12,15,16,20),(0,7,11,14,15,19),
         (0,11,13,14,15,19),(0,4,6,21,25,34),(0,1,7,22,23,32),
         (0,3,11,18,19,35),(0,5,8,11,19,27),(0,1,7,15,22,32),
         (0,1,7,15,23,32),(0,1,15,22,23,32),(0,4,5,11,26,36),
         (0,4,5,26,27,36)}
anchors |= {rev(T) for T in anchors}
ps=(11,13,17,19,23,29,31,37,41,43,47)
ex={}
for U in sorted(near):
    A=U[:6]; d=U[7]; B=norm(U[7:])
    for T in (A,B):
        if T not in anchors: continue
        for p in ps:
            if min(len({i%p for i in V}) for V in (A,B))<6: continue
            da=affine(A,p); db={(i-d)%p for i in affine(B,p)}
            if not da or not db or da&db: continue
            n,u,log=disk(T,p)
            if log[1]: ex.setdefault(U,[]).append((T,p,n,u,log,tuple(sorted(da)),tuple(sorted(db))))
print("certified near sets passing the two explicit old cuts",len(ex))
print("first usable prime per set",Counter(v[0][1] for v in ex.values()))
for U,v in list(ex.items())[:12]: print("excluded",U,v[0])
print("main anchor",getmodel(S[:6]),"17-adic certificate",disk(S[:6],17))
```
