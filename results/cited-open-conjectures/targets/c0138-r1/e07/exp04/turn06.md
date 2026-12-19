```python
from math import factorial
from mpmath import iv
import numpy as np

E=(-1,1,0,0,0)
F=(-1,0,1,1,0)
G=(1,1,0,0,0)
branches=[(109,23,(1,-1,1,0,1)),(151,22,(1,1,0,-1,1)),
          (151,25,(1,2,1,-1,0)),(151,49,(-1,2,0,-1,1)),
          (151,90,(-1,2,0,1,0)),(151,116,(1,1,2,0,0))]

def ev(c,x):
    y=0
    for v in reversed(c):
        y=y*x+v
    return y

# Global input bound via the Gyory-Yu S-unit theorem, applied in the
# splitting field L=Q(A,zeta_5), [L:Q]=20. For beta_i=p-u*A*zeta^i,
# X=(zeta/(1+zeta))*beta_0/beta_1 and 1-X are both S-units.
# S contains the 10 complex places and the primes above 3 and ell.
# There are at most 5 above 3 (residue degree divisible by 4).
iv.dps=70
A=iv.exp(iv.ln(2)/5)
Z=iv.exp(2*iv.pi*iv.mpc(0,1)/5)
L=[]
for t in (1,2):
    for i in range(5):
        row=[2*iv.ln(abs(ev(g,A*Z**((i+t*j)%5))))
             for g in (E,F) for j in range(4)]
        row.append(2*iv.ln(abs(1+Z**t)))
        L.append(row)
L=L[:9]
def ivdet(W):
    W=[r[:] for r in W]
    ans=1
    for i in range(len(W)):
        j=next(j for j in range(i,len(W)) if abs(W[j][i])>0)
        if i!=j:
            W[i],W[j]=W[j],W[i]
            ans=-ans
        pivot=W[i][i]
        ans=ans*pivot
        for j in range(i+1,len(W)):
            v=W[j][i]/pivot
            for k in range(i+1,len(W)):
                W[j][k]=W[j][k]-v*W[i][k]
    return ans
reg=abs(ivdet(L))
print("ordinary unit subregulator",reg,flush=True)
assert reg>0 and reg<10**16
D=(5**5*2**4)**4*(5**3)**5  # discriminant of product basis
# Minkowski: ideals of norm <= 2^20 sqrt(D) cover the classes.
# Count them using zeta_L(2)<2^20.
hcap=2**60*D
# R_S <= h_L R_L product log N(p); log(151^20)<101.
Rcap=hcap*10**16*101**25
Pcap=151**20
s=35
gy=(16*20*s)**(2*(s+3))*Pcap*(1+Rcap.bit_length())*Rcap
# h(p/u) <= 2*h(X)+6 by inversion of its linear fractional expression.
# log|beta_i| in absolute value <= 4 log(3 max(p,|u|)).
# All four generator logs have absolute value < 16 by their norms.
# a,b <= 5 log(3 max(p,|u|)); inverse unit-log row sums <1.
B=200*(2*gy+8)
print("D bound",D,"R_S upper bound <10^",len(str(Rcap)),
      "exponent bound <10^",len(str(B)),flush=True)
assert B<10**520

def det(W):
    W=[r[:] for r in W]
    sign=prev=1
    for i in range(len(W)-1):
        if not W[i][i]:
            j=next((j for j in range(i+1,len(W)) if W[j][i]),None)
            if j is None: return 0
            W[i],W[j]=W[j],W[i]
            sign=-sign
        v=W[i][i]
        for j in range(i+1,len(W)):
            for k in range(i+1,len(W)):
                W[j][k]=(W[j][k]*v-W[j][i]*W[i][k])//prev
        prev=v
    return sign*W[-1][-1]

def reduce_rows(W,U):
    shift=max(0,max(abs(x).bit_length() for r in W for x in r)-44)
    V=np.array([[float(x>>shift) for x in r] for r in W])
    i=1
    while i<6:
        _,R=np.linalg.qr(V.T)
        for j in range(i-1,-1,-1):
            t=round(R[j,i]/R[j,j])
            if t:
                V[i]-=t*V[j]
                R[:,i]-=t*R[:,j]
                W[i]=[x-t*y for x,y in zip(W[i],W[j])]
                U[i]=[x-t*y for x,y in zip(U[i],U[j])]
        if R[i,i]**2+R[i-1,i]**2>=.8*R[i-1,i-1]**2:
            i+=1
        else:
            V[[i,i-1]]=V[[i-1,i]]
            W[i],W[i-1]=W[i-1],W[i]
            U[i],U[i-1]=U[i-1],U[i]
            i=max(i-1,1)

Hbits=5376
iv.prec=Hbits+128
A=iv.exp(iv.ln(2)/5)
xs=[A*iv.exp(2*j*iv.pi*iv.mpc(0,1)/5) for j in (1,2)]
def angles(g):
    vals=[]
    for x in xs:
        y=(1<<Hbits)*10*iv.arg(ev(g,x))/iv.pi
        n=int(y.a)
        if y.a<0:
            n-=1
        assert y>n and y<n+1
        vals.append(n)
    return vals
base=[angles(g) for g in (E,F,G)]
for ell,rr,H in branches:
    arr=base+[angles(H)]
    U=[[int(i==j) for j in range(6)] for i in range(6)]
    for h in range(8,Hbits+1,8):
        M=1<<h
        V=[[x>>(Hbits-h) for x in row] for row in arr]
        W=[r[:4]+[r[4+j]*M+sum(r[t]*V[t][j] for t in range(4))
                   for j in range(2)] for r in U]
        reduce_rows(W,U)
    D0=abs(det(W))
    co=max(sum(abs(det([r[:i]+r[i+1:] for n,r in enumerate(W) if n!=j]))
               for i in range(6)) for j in range(6))
    assert D0==M*M and D0>(4*B+1)*co
    print("ell",ell,"root",rr,"arch vector sup norm >= 2^",
          (D0//co).bit_length()-1,flush=True)

# If u>0 and u^5>100*2^Hbits*T, beta_j/u differs from
# A*(1-zeta^j) by at most T/u^5. The latter angles are in (2pi/20)Z.
# Thus the angle lattice would contain a vector of sup norm <=4B+1.
# For u<=0, 2|u|^5 <= T without any angle estimate.
for ell,bmax in [(109,1038),(151,970)]:
    TC=3**4430*ell**bmax
    u5cap=100*(1<<Hbits)*TC
    p5cap=TC+2*u5cap
    N=(p5cap.bit_length()+4)//5
    Bsmall=200*(N+2)
    assert Bsmall<2**24 and N<16384
    print("support",ell,"p, |u| < 2^",N,"second exponent bound",Bsmall,
          "hence a<=33,b<=8",flush=True)
```
