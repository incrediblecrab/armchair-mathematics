```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import xor
from fractions import Fraction as F
from collections import Counter, defaultdict
from math import gcd, prod, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sympy import Matrix

# Use the Mordell-Weil sieve constructively: look for rational points on the
# 48,397 affine representatives in nP+A, 2<=n<=32, A in J[2](Q).
# This limits the multiple, NOT the numerator or denominator of T.
# On y^2=f(z)=prod(1+4hz), P=(0,1), O=infinity and T=1/(4z).
# A is represented by r<=2 finite branch points, with product g(z).
# A point in nP+A exists iff there is a section gU+yV, of pole order
# <=n+r+1 at O, vanishing to order n at P. The residual point gives T.
NMAX=32
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
using namespace std;
constexpr unsigned p=65521;
constexpr int B=32,D=20;
unsigned iv[p];
using Series=array<unsigned,B+1>;
using Mat=array<array<unsigned,D>,D>;
unsigned submul(unsigned a,unsigned b,unsigned c){
 return (p*p+a-b*c)%p;
}
bool singular(Mat A,int lo,int hi){
 for(int i=lo;i<=hi;i++){
  int k=i;while(k<=hi&&!A[k][i])++k;
  if(k>hi)return true;
  if(k!=i)swap(A[k],A[i]);
  for(int j=i+1;j<=hi;j++){
   unsigned t=A[j][i]*iv[A[i][i]]%p;
   if(t)for(int b=i+1;b<=hi;b++)A[j][b]=submul(A[j][b],t,A[i][b]);
  }
 }
 return false;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 iv[1]=1;for(unsigned i=2;i<p;i++)iv[i]=p-(p/i)*iv[p%i]%p;
 int H[5],id=0;
 while(cin>>H[0]>>H[1]>>H[2]>>H[3]>>H[4]){
  Series f{},y{};f[0]=y[0]=1;
  for(int h:H)for(int i=5;i;i--)f[i]=(f[i]+4*h*f[i-1])%p;
  for(int i=1;i<=B;i++){
   unsigned s=f[i];
   for(int j=1;j<i;j++)s=submul(s,y[j],y[i-j]);
   y[i]=s*iv[2]%p;
  }
  for(unsigned mask=0;mask<32;mask++){
   int r=__builtin_popcount(mask);if(r>2)continue;
   Series t=y;
   for(int i=0;i<5;i++)if(mask>>i&1)
    for(int k=1;k<=B;k++)t[k]=submul(t[k],4*H[i],t[k-1]);
   for(int parity=0;parity<2;parity++){
    int n0=2+parity;
    while(n0+r+1<5)n0+=2;
    int L=(B-n0)/2+1;
    assert(L<=D);
    int s=(n0+r+1)/2-r+1;
    Mat A{};
    for(int i=0;i<L;i++)for(int j=0;j<L;j++)A[i][j]=t[s+i+j];
    for(int i=0;i<L;i++){
     if(!A[i][i]){
      for(int k=i;k<L;k++)if(singular(A,i,k))
       cout<<id<<' '<<mask<<' '<<n0+2*k<<'\n';
      break;
     }
     for(int j=i+1;j<L;j++){
      unsigned v=A[j][i]*iv[A[i][i]]%p;
      if(v)for(int k=i+1;k<L;k++)A[j][k]=submul(A[j][k],v,A[i][k]);
     }
    }
   }
  }
  id++;
 }
}
'''
def affine(S):
    lo,hi=S[0],S[-1]; g=gcd(*(h-lo for h in S))
    K=tuple((h-lo)//g for h in S); R=tuple((hi-h)//g for h in reversed(S))
    return (K,lo,g) if K<=R else (R,hi,-g)

raw={}
for r in combinations(range(1,29),5):
    S=(0,)+r; raw[S]=affine(S)
reps=sorted({h for h,b,d in raw.values()})
assert len(reps)==48397
with TemporaryDirectory(prefix="mw_theta_") as tmp:
    path=Path(tmp); src=path/"theta.cpp"; exe=path/"theta"
    src.write_text(cpp)
    run(["g++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    data="".join(" ".join(map(str,H[1:]))+"\n" for H in reps)
    passed=run([str(exe)],input=data,text=True,capture_output=True,check=True,timeout=155).stdout.splitlines()
print("Affine classes, torsion translates per multiple, maximum multiple, modular survivors:",
      len(reps),16,NMAX,len(passed),flush=True)

def mul(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B): C[i+j]+=a*b
    return C
@lru_cache(maxsize=256)
def series(H):
    f=[1]
    for h in H[1:]: f=mul(f,[1,4*h])
    y=[1]
    for i in range(1,NMAX+1):
        a=(f[i] if i<len(f) else 0)-sum(y[j]*y[i-j] for j in range(1,i))
        assert not a%2
        y.append(a//2)
    return f,y
def exact(H,mask,n):
    f,y=series(H); c=y[:]; g=[1]; r=mask.bit_count()
    for i,h in enumerate(H[1:]):
        if mask>>i&1:
            g=mul(g,[1,4*h])
            for j in range(1,len(c)): c[j]-=4*h*c[j-1]
    d=n+r+1; u=d//2-r; v=(d-5)//2
    assert u+v+2==n
    A=[[c[i-j] if i>=j else 0 for j in range(v+1)] for i in range(u+1,n)]
    if not v:
        if A[0][0]: return False,None
        V=[1]
    else:
        ker=Matrix(A).to_DM().nullspace().to_Matrix()
        if not ker.rows: return False,None
        assert ker.rows==1
        V=[int(t) for t in ker.row(0)]
        a=gcd(*V); V=[t//a for t in V]
    cv=mul(c,V); U=[-t for t in cv[:u+1]]
    assert not any(cv[u+1:n])
    gu=mul(g,U); left=mul(gu,gu); right=mul(f,mul(V,V))
    R=[(left[i] if i<len(left) else 0)-(right[i] if i<len(right) else 0)
       for i in range(max(len(left),len(right)))]
    assert not any(R[:n])
    # R/x^n is g times a constant or a linear polynomial L.
    R=R[n:]; a=R[0] if R else 0
    b=(R[1] if len(R)>1 else 0)-a*(g[1] if len(g)>1 else 0)
    check=mul(g,[a,b])
    assert (a or b) and all((R[i] if i<len(R) else 0)==(check[i] if i<len(check) else 0)
                              for i in range(max(len(R),len(check))))
    if not b: return True,F(0)       # residual O, finite sextic branch T=0
    if not a: return True,None       # residual z=0, sextic infinity
    T=F(-b,4*a)
    z=prod(T.numerator+h*T.denominator for h in H)
    assert z>=0 and isqrt(z)**2==z
    return True,T

nonbranch=defaultdict(set); bymultiple=Counter(); exactn=0; highwitness=None
for line in passed:
    i,m,n=map(int,line.split()); H=reps[i]
    ok,t=exact(H,m,n)
    if not ok: continue
    exactn+=1
    if t is not None and -t not in H:
        nonbranch[H].add(t); bymultiple[n]+=1
        if highwitness is None or t.denominator>highwitness[0].denominator:
            highwitness=t,H,tuple(h for j,h in enumerate(H[1:]) if m>>j&1),n
print("Exact theta incidences, nonbranch incidences by multiple:",exactn,sorted(bymultiple.items()))
print("Affine curves with nonbranch points, distinct (H,T):",len(nonbranch),sum(map(len,nonbranch.values())))
print("Largest-denominator raw witness (T,H,branch subset,n):",highwitness,flush=True)

@lru_cache(None)
def char(n):
    v=int(n<0);n=abs(n)
    for i,p in enumerate((2,3,5,7,11,13,17,19,23),1):
        while n%p==0: v^=1<<i;n//=p
    assert n==1
    return v
def rat(a,b):
    g=gcd(a,b)*(1 if b>0 else -1)
    return a//g,b//g
def model(H):
    best=None; Ms=[]
    for A in (H,H[::-1]):
        for i in range(6):
            J=A[i:]+A[:i]; a,b,c=J[:3]; u=b-c; v=b-a
            twist=char(u)^char(a-c)^char(v)^reduce(xor,(char(h-c) for h in H if h!=c))
            k=tuple(rat(u*(h-a),v*(h-c)) for h in J[3:])+(twist,)
            if best is None or k<best: best=k;Ms=[]
            if k==best: Ms.append((u,-u*a,v,-v*c))
    return best,Ms
def inv(M):
    a,b,c,d=M
    return d,-b,-c,a
def mob(M,z):
    a,b,c,d=M
    if z is None: return F(a,c) if c else None
    return F(a*z+b,c*z+d) if c*z+d else None
def hits(a,q):
    return tuple(i for i in range(57) if (z:=a+i*q)>=0 and isqrt(z)**2==z)
models={H:model(H) for H in reps}; points=defaultdict(set)
for H,ts in nonbranch.items():
    k,Ms=models[H]
    points[k].update(mob(M,-t) for M in Ms for t in ts)
lift={}
for H,(k,Ms) in models.items():
    if k in points:
        lift[H]={z for M in Ms for t in points[k] if (z:=mob(inv(M),t)) is not None}
large=set(); genu=set(); hi=Counter(); bestden=(0,None)
outrect=0
for S,(H,b,d) in raw.items():
    for z in lift.get(H,()):
        t=-d*z-b; a,q=t.numerator,t.denominator
        v=prod(a+q*h for h in S)
        assert v>=0 and isqrt(v)**2==v
        good=all((v0:=a+q*h)>=0 and isqrt(v0)**2==v0 for h in S)
        if q<=10000 and not good: continue
        if q>10000:
            hi[q]+=1
            outrect+=abs(a)>500000 or q>500000
            large.update((a+j*q,q) for j in range(S[-1]-56,1))
            if q>bestden[0]: bestden=(q,(a,q,S,isqrt(v)))
        if good: genu.add((a,q,S))
gw={(a+j*q,q) for a,q,S in genu for j in range(S[-1]-56,1)}
W=large|gw; counts={w:hits(*w) for w in W}
print("Large-denominator incidences, distinct denominators, outside previous rectangle:",
      sum(hi.values()),len(hi),outrect)
print("Largest transported high-denominator certificate (a,q,H,square root of integer product):",bestden[1])
print("Genuine six-square cases, their distinct q, genuine cases with q>10000:",
      len(genu),sorted({q for a,q,S in genu}),[(a,q,S) for a,q,S in genu if q>10000])
print("All containing windows from listed q>10000:",len(large),
      "square-count histogram:",sorted(Counter(len(counts[w]) for w in large).items()))
print("All containing windows from six genuine squares:",len(gw),
      "square-count histogram:",sorted(Counter(len(counts[w]) for w in gw).items()))
print("Benchmark and strict wins:",hits(1,24),[(w,I) for w,I in sorted(counts.items()) if len(I)>12])
```
