```python
from fractions import Fraction as F
from functools import cache
from math import comb

# Close the original grouped-shift argument itself: remove the +2,+3
# jumps, certify the remaining unit-jump sector at large degree, then
# put the mixed residue and the physical row prefactor back. In the
# residual range compare unit-only and full determinants directly.
H = 1024
ij = [(i,k-i) for k in range(1,5) for i in range(1,k+1)]
splits = {(i,j): [(a,b,i-a,j-b) for a,b in ij if a<i and b<=j] for i,j in ij}

def Hn(n):
    return sum((F(1,j) for j in range(1,n+1)),F(0))

def shifted_ok(c,A):
    vals = [sum(comb(i,j)*c[i]*A**(i-j) for i in range(j,5)) for j in range(5)]
    return vals[0]>0 and min(vals)>=0

# Physical unit-only variable v=A(t)exp((1-t)x), where
# A(t)=t-t^3-t^4/2. The Volterra recurrence is the same as for the
# full determinant except for -t*v^2*d_v log(A_h). Endpoint substitution
# v=A(t), NOT v=t, is essential at degrees 3 and 4.
prev,cur = {},{(1,0):F(1)}
pref = [F(0)]*5
slope = [None]*5
C = {2:3,3:4,4:6}
CL = {2:F(7,2),3:F(5),4:F(8)}
seed = {k:F(0) for k in C}
exc = {}
alpha = []
for h in range(1,H+2):
    s = (h+1)//2
    B = {u:cur.get(u,F(0))/s for u in ij}
    L = {}
    for i,j in ij:
        L[i,j] = B[i,j]-sum(((a+b)*L[a,b]*B[c,d] for a,b,c,d in splits[i,j]),F(0))/(i+j)
    def endpoint(V):
        w = [F(0)]+[sum(V[i,k-i] for i in range(1,k+1)) for k in range(1,5)]
        w[3] -= V[1,0]
        w[4] -= V[1,0]/2+V[1,1]+2*V[2,0]
        return w
    ell = endpoint(L)
    assert ell[1]>=1
    if h<=32:
        alpha.append([s]+[s*y for y in endpoint(B)[1:]])
    for k in C:
        assert abs(ell[k])<=CL[k]*h**(k-1)
        if h>=H:
            seed[k] = max(seed[k],sum(abs(cur.get((i,k-i),0))
                                      for i in range(1,k+1))/F(h**k))
    if h<=H:
        for k in range(1,5):
            pref[k] += ell[k]
        for k in C:
            x = ell[k]/ell[1]
            slope[k] = x if slope[k] is None else min(slope[k],x)
        b = [0,0]+[pref[k]-slope[k]*pref[1] for k in C]
        c = [24*b[4],24*(b[3]+slope[4]),12*b[2]+24*slope[3],12*slope[2],F(1)]
        d = max(8,h)
        while not shifted_ok(c,pref[1]+d-h):
            d += 1
        if d>max(8,h):
            exc[h] = d
    nxt = {(i,j):(prev.get((i,j),0)+int((i,j)==(1,0))+i*L[i,j]
                  +(i-1)*L.get((i-1,j),0)-i*L.get((i,j-1),0)
                  -(i-1)*L.get((i-1,j-1),0)) for i,j in ij}
    prev,cur = cur,nxt
print("unit-only: exact finite-height cutoffs",exc,flush=True)

@cache
def S(a,b):
    x=F(1,2**a)
    m=[1/(1-x)]
    for k in range(1,b+1):
        m.append(x/(1-x)*sum(comb(k,j)*m[j] for j in range(k)))
    return sum(comb(b,j)*9**(b-j)*m[j] for j in range(b+1))/H**a

force={2:S(1,2)+2*S(1,1),
       3:3*(3*S(1,1)+4*S(1,0))+S(2,3)+2*S(2,2)+S(2,1),
       4:16*S(1,1)+42*S(1,0)+3*(4*S(2,2)+6*S(2,1))+S(3,4)+2*S(3,3)
         +6*S(2,0)+S(3,2)}
nonlin={2:S(1,2)/2,
        3:3*S(1,1)+S(2,3)/3+S(2,1),
        4:4*S(1,1)+F(9,2)*S(1,0)+3*S(2,2)+S(3,4)/4
          +6*S(2,0)+S(3,2)+S(3,1)/2}
for k in C:
    top = -((-1000*seed[k])//1)
    cap = 2*(F(top,1000)+force[k])
    print("unit-only order,upper seed in thousandths,B upper,endpoint-log upper",
          k,top,cap,C[k]+nonlin[k],flush=True)
    assert cap<C[k] and C[k]+nonlin[k]<CL[k]
a=F(15,2)
assert 1+Hn(H)<9 and 1+Hn(H//2)>=a
margin=1-sum((12 if k==2 else 24)*CL[k]*(k-1)**(k-1)/
             (k**k*a*(a*(1-F(1,k)-F(1,H))-1)**(k-1)) for k in CL)
assert margin>0
print("unit-only, ALL heights >=1024: quartic margin",margin,flush=True)

cut=max(exc.values(),default=8)
M=max(cut,32)
w=[[int(d==k==0) for k in range(5)] for d in range(5)]
pure=[]
for n in range(1,M+2):
    pure.append(tuple(F(sum(row[k] for row in w),2**k) for k in range(5)))
    v=[[(n+d)*row[k]-(2*d*row[k-1] if k else 0)
        for k in range(5)] for d,row in enumerate(w)]
    w=[row.copy() for row in v]
    for d in range(1,5):
        for k in range(d,5):
            w[d][k]+=2*v[d-1][k-1]
            if k>=3:w[d][k]-=8*v[d-1][k-3]
            if k>=4:w[d][k]-=8*v[d-1][k-4]

tab={0:(1,0,0,0,0)}
for step in range(1,65):
    new={}
    for h,v in tab.items():
        dest=[]
        if h+1<=64-step:dest.append((h+1,v))
        if h:dest.append((h-1,[sum(v[i]*alpha[h-1][k-i] for i in range(k+1))
                              for k in range(5)]))
        for j,w in dest:
            old=new.get(j,(0,)*5)
            new[j]=tuple(a+b for a,b in zip(w,old))
    tab=new
    if step%2==0:
        assert tab[0]==pure[step//2]
print("first 32 unit-only moments match independent Dyck reconstruction exactly",flush=True)

# Work integrally at t=2y for the final direct certificates.
pure=[tuple(int(x*2**k) for k,x in enumerate(v)) for v in pure]
def actual(n):
    v=[1,0,0,0,0]
    for h in range(1,n+1):
        v=[(n+1-h)*v[k]+(2*h*v[k-1] if k else 0) for k in range(5)]
    return tuple(v)
full=[actual(n) for n in range(M+1)]
def determinants(entries):
    @cache
    def det(J):
        if not J:return (1,0,0,0,0)
        r=len(J)-1
        a=b=c=d=e=0
        for i,j in enumerate(J):
            v,w,x,y,z=entries[r+j]
            H,K,L,M,N=det(J[:i]+J[i+1:])
            s=(-1)**(r+i)
            a+=s*v*H
            b+=s*(v*K+w*H)
            c+=s*(v*L+w*K+x*H)
            d+=s*(v*M+w*L+x*K+y*H)
            e+=s*(v*N+w*M+x*L+y*K+z*H)
        return a,b,c,d,e
    return det
pure_det,full_det=map(determinants,(pure,full))

def lists(prefix,start,r,budget):
    if not r:
        yield prefix
    else:
        for j in range(start,(budget-comb(r,2))//r+1):
            yield from lists(prefix+(j,),j+1,r-1,budget-j)

count=negative=zero=pureneg=purezero=0
witness=None
for r in range(1,cut+1):
    B=comb(r,2)
    if 2*B>=cut:break
    least=None
    number=pn=pz=0
    for J in lists((),0,r,cut-1-B):
        D=B+sum(J)
        if D<8:continue
        p=F(pure_det(J)[4],16)
        f=full_det(J)
        g=F(f[4],16)
        row=B*(F(f[1],2)-F(f[0],2))
        if r>=2:
            assert row>=0 and g-p-row>0,(J,D,p,g,row)
        if p<0:
            item=(D,r,J,p,g,row,g-p-row)
            if witness is None or item<witness:witness=item
        if g<=0:
            print("FULL QUARTIC",g,"I",tuple(range(r)),"J",J,"D",D,flush=True)
        number+=1
        pn+=p<0
        pz+=p==0
        negative+=g<0
        zero+=g==0
        least=min(least or (g,J),(g,J))
    count+=number
    pureneg+=pn
    purezero+=pz
    print("rank,count,unit-only negative/zero,least full (c4,J)",
          r,number,pn,pz,least,flush=True)
print("grouped proof finite remainder: 8<=D<",cut,
      "count,full negative/zero,unit-only negative/zero",count,negative,zero,pureneg,purezero,
      "first unit-only negative (D,r,J,unit c4,full c4,row correction,mixed residue)",
      witness,flush=True)
```
