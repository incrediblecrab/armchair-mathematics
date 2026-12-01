```python
from functools import cache
from math import comb, factorial
from time import monotonic

N=73
D=N+1
C=cache(comb)
start=monotonic()

@cache
def B(n,k,t):
    if k<0 or n<k: return 0
    return 1 if n==0 else (t+k)*B(n-1,k,t)+B(n-1,k-1,t)

@cache
def tipped_row(h,l,uv,ab):
    return make_row(h,l,uv,ab,1)

def make_row(h,l,uv,ab,w):
    out=[]
    for j in range(1,h+1):
        for k in range(l+1):
            t=j*w
            a=B(l,k,0)-ab*B(l-2,k-1,0)
            b=ab*B(l-2,k-2,0)
            c=B(l,k,t)-ab*B(l-2,k-1,t)
            e=ab*B(l-2,k-2,t)
            for hit,pair in [(0,(a-b,b)),(1,(c-a-e+b,e-b))]:
                if not hit and j<h and uv: continue
                for hole,v in enumerate(pair):
                    if v: out.append((j,k,int(j==2 and uv and not hit),hole,v*w**(h-j)))
    return out

@cache
def Htip(h,l,uv,ab):
    return rec(h,l,uv,ab,1,None)

def rec(h,l,uv,ab,tip,untip):
    r=h+l-tip
    if not r: return (1,)
    diff=[0]*(r+2)
    for nt in range(tip,2):
        if nt: row=tipped_row(h,l,uv,ab)
        else: row=make_row(h,l,uv,ab,q)
        for j,k,u,b,v in row:
            d=r-(j+k-nt)
            if not d: continue
            p=Htip(j,k,u,b) if nt else untip(j,k,u,b)
            c=v if d%2 else -v
            for i,a in enumerate(p):
                z=c*a
                diff[i]+=z
                diff[i+d+1]-=z
    s=0
    out=[]
    for z in diff[:r+1]:
        s+=z
        out.append(s)
    assert out.pop()==-(-1)**r and out==out[::-1]
    return tuple(out)

def gamma(H):
    n=len(H)-1
    a=list(H)
    g=[]
    for i in range(n//2+1):
        v=a[i]
        g.append(v)
        for k in range(n-2*i+1):
            a[i+k]-=v*C(n-2*i,k)
    assert not any(a)
    return g

def compute():
    @cache
    def untip(h,l,u,b):
        return rec(h,l,u,b,0,untip)
    g=gamma(untip(2,N,1,1))
    untip.cache_clear()
    return g

# A flag only accumulates powers of q when old blocks merge untipped:
# each exponent is at most that step's block loss. Total degree <= N+1.
samples=[]
for q in range(1,D+2):
    samples.append(compute())
    B.cache_clear()
    if q%25==0: print("evaluated through q",q,"seconds",round(monotonic()-start,1),flush=True)

# Interpolate in y=q-1 using exact forward differences.
nvar=len(samples[0])
T=[[0]*nvar for _ in range(D+1)]
z=[1]
fac=factorial(D)
for k in range(D+1):
    for j,a in enumerate(z):
        f=a*(fac//factorial(k))
        for i,v in enumerate(samples[0]):
            T[j][i]+=f*v
    samples=[[b-a for a,b in zip(row,nxt)] for row,nxt in zip(samples,samples[1:])]
    z=[a-k*b for a,b in zip([0]+z,z+[0])]
assert all(v%fac==0 for p in T for v in p)
T=[[v//fac for v in p] for p in T]
q=79
assert compute()==[sum(p[i]*78**j for j,p in enumerate(T)) for i in range(nvar)]
print("interpolation verified at withheld q=79; degrees",D,nvar-1,flush=True)

def transform(a,b):
    # Re-expand around q=a, then for a finite interval homogenize using
    # q=a+(b-a)*t/(1+t). Positive coefficients suffice for a fixed sign.
    R=[[0]*nvar for _ in T]
    for j,p in enumerate(T):
        for k in range(j+1):
            v=C(j,k)*(a-1)**(j-k)
            for i,c in enumerate(p): R[k][i]+=v*c
    if b is None: return R
    Z=[[0]*nvar for _ in T]
    for k,p in enumerate(R):
        for j in range(k,D+1):
            v=(b-a)**k*C(D-k,j-k)
            for i,c in enumerate(p): Z[j][i]+=v*c
    return Z

def ipoly(p,a,shift):
    z=p[-1]
    for k,c in enumerate(p[-2::-1],1):
        z=z*a+(c<<(k*shift))
    return z

def cert(a,b):
    R=[p for p in transform(a,b) if any(p)]
    ct=0
    if all(p[0]>0 and p[-1]>0 for p in R):
        for div in (8,32):
            ct=0
            sign=1
            for e in range(-130,18):
                shift=div.bit_length()-1+max(0,-e)
                for k in range(div,2*div):
                    num=-k*(1<<max(0,e))
                    if sign*ipoly(R[0],num,shift)>=0 or sign*ipoly(R[-1],num,shift)>=0:
                        continue
                    if all(sign*ipoly(p,num,shift)<0 for p in R[1:-1]):
                        ct+=1
                        sign=-sign
            ct+=sign!=(-1)**(nvar-1)
            if ct==nvar-1: break
    print("q interval",a,b,"uniform root brackets",ct,"of",nvar-1,
          "seconds",round(monotonic()-start,1),flush=True)
    return ct==nvar-1

if not cert(2,None):
    for a,b in [(2,4),(4,8),(8,16),(16,32),(32,64),(64,128),(128,512),(512,None)]:
        cert(a,b)
```
