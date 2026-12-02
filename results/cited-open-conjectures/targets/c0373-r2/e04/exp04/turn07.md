```python
from fractions import Fraction as Q
from math import factorial, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

start = time.monotonic()

# Close the m>=128 tail. With J=s(s-1)/2 and L=log(n/s^2),
# F_s is the sum of the balanced multinomial entropy gap and
# sum_{i=1}^s sum_{j=1}^{s-i} log((lambda_i+j)/j).
# The gap is in [0,(s-1)log(n+1)], since the balanced multinomial
# is maximal and there are at most (n+1)^(s-1) compositions.
# Hence JL <= F_s <= JL+J log(1+s^2/n)+s^2+(s-1)log(n+1):
# sum_{j<s}(s-j)log(s/j) <= s log(s^s/s!) <= s^2.
m0 = 128
# log(128^2)>9, exactly: log(2)>2/3 by the atanh series.
assert 14*Q(2,3)>9
# For m<=s<=m² we have log(n+1)<=4L and s²/n<=1/m².
upper = 1+Q(1,9*m0**2)+Q(2*m0,9*(m0-1))+Q(8,m0)
assert upper<Q(4,3)
# B_m<3/8: D_m=-2n log(1-1/m²)>=2m^4, while
# 4F_m <=(32/3)m² log(m)<=(32/3)m³.
assert m0**3*(2*m0-Q(32,3))>2
# B_{m²}>1: r=0, D_{m²}<=3m² and 4F_{m²}>=36J.
assert 2*m0**4<=3*(m0**4-1) and 18*(m0**2-1)>3
# At the first B-inconclusive k, B_{k-1}<=3/8. Transfer D_{k-1}
# to D_k using D_k/D_{k-1} >= ((k-1)^2-1)/k² = 1-2/k.
k0 = m0+1
assert 1-Q(2,k0)>=Q(49,50) and 1-Q(2,9*k0)>=Q(49,50)
assert Q(2,9*k0)<Q(1,100)
# Thus F_{k+-1} >=(49/50)JL, log binom(k-1,r')<=JL/100.
coef = 4*Q(4,3)-2*Q(49,50)-(1-Q(2,k0))*4*(Q(49,50)-Q(1,100))
assert coef == -Q(96,215)
bits = int(-coef*(k0*(k0-1)//2)*14)
print("All m>=128: first B-inconclusive k exists in (m,m²];",
      "log(q_k)/(J log(n/k²)) <=",coef,"; q_k <= 2^-",bits,flush=True)

# For n>=30456, all eight B anchors apply, and
# F_7+F_9 >= (21+36)log(256). This compares the infinite tail
# with the exact finite-range maximum at n=1281, not just with 3/8.
floor1281=323358824160859396154658692913556438642673
assert 30456>=256*9**2 and 3*10**60 < 8*(1<<456)*floor1281
print("k=8: global argmax for n>=1281 is 1281; n>=30456 has q<=3/(8*2^456).")
def parts(n,cap):
    if n==0: yield ()
    for i in range(1,min(cap,n)+1):
        for t in parts(n-i,i): yield (i,)+t
row=[0]*17
for lam in parts(16,16):
    den=prod(x-j+sum(y>j for y in lam[i+1:]) for i,x in enumerate(lam) for j in range(x))
    f,r=divmod(factorial(16),den)
    assert r==0
    row[lam[0]]+=f*f
assert sum(row)==factorial(16)
print("k=8 global initial maximum: n=16, exact q =",Q(row[7]*row[9],row[8]**2),flush=True)

# One more direct comparison from Gessel, at the m=11 boundary k=21.
# Generate the bivariate determinant by exact integer grid interpolation.
src=r'''
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <algorithm>
#include <stdexcept>
using namespace std; using Z=mpz_class; using V=vector<Z>; using M=vector<V>;
Z det(M a){
 int n=a.size(),sign=1; Z prev=1;
 for(int i=0;i<n-1;i++){
   if(!a[i][i]){int j=i+1;while(j<n&&!a[j][i])++j;
     if(j==n)return 0;swap(a[i],a[j]);sign=-sign;}
   for(int j=i+1;j<n;j++)for(int l=i+1;l<n;l++){
     Z b=a[i][i]*a[j][l]-a[j][i]*a[i][l];
     if(i)mpz_divexact(b.get_mpz_t(),b.get_mpz_t(),prev.get_mpz_t());
     swap(b,a[j][l]);
   }
   prev=a[i][i];
 }
 return sign*a.back().back();
}
Z sample(int k,int y,int z){
 V I(k);I[0]=1;I[1]=z;
 for(int j=1;j<k-1;j++)I[j+1]=I[j-1]-(j*y)*I[j];
 int l=k/2,b=k-l;M A(l,V(l)),S(b,V(b));
 for(int i=0;i<l;i++)for(int j=0;j<l;j++){
   A[i][j]=I[abs(i-j)]-I[k-1-i-j];S[i][j]=I[abs(i-j)]+I[k-1-i-j];}
 if(k%2){for(int i=0;i<l;i++){S[i][l]=I[l-i];S[l][i]=2*I[l-i];}S[l][l]=1;}
 return det(A)*det(S);
}
V interp(V v){
 int n=v.size();V h(n),p;Z f=1;
 for(int i=0;i<n;i++){
   if(i)f*=i;
   if(!mpz_divisible_p(v[0].get_mpz_t(),f.get_mpz_t()))throw runtime_error("interp");
   mpz_divexact(h[i].get_mpz_t(),v[0].get_mpz_t(),f.get_mpz_t());
   for(int j=0;j<n-i-1;j++)v[j]=v[j+1]-v[j];
 }
 for(int i=n-1;i>=0;i--){
   V q(p.size()+1);q[0]=h[i];
   for(int j=0;j<(int)p.size();j++){q[j]-=i*p[j];q[j+1]+=p[j];}
   p.swap(q);
 }
 return p;
}
struct Term{int s,b,j;Z v;};
int main(int argc,char**argv){
 int k=stoi(argv[1]),n=stoi(argv[2]),prec=4608;
 // For any permutation, sum |i-perm(i)| <= 2 sum_{i=1}^{k-1} min(i,k-i).
 int D=k*k/2;M by(k+1,V(D+1));
 for(int y=0;y<=D;y++){
   V v(k+1);for(int z=0;z<=k;z++)v[z]=sample(k,y,z);v=interp(v);
   for(int j=0;j<=k;j++)by[j][y]=v[j];
 }
 vector<Term> p;int S=0,T=0,lo=0;Z cross=0;
 for(int j=k;j>=0;j--){
   V c=interp(by[j]);Z w=0;
   for(int d=D;d>=0;d--){
     w=w*(D+1)+c[d];if(!c[d])continue;
     if((d-j)%2)return 2;
     int s=(d-j)/2,b=(d+j)/2;S=max(S,s);T=max(T,b);lo=min(lo,s);
     p.push_back({s,b,j,c[d]});
   }
   cross=cross*(k+1)+w;
 }
 if(cross!=sample(k,D+1,k+1))return 3;
 V wa(S-lo+1),wb(T+1),a(k+1);wa.back()=1;wb.back()=1;
 for(int i=S;i>lo;i--)wa[i-1-lo]=wa[i-lo]*(n+i);
 for(int i=T;i>0;i--)wb[i-1]=wb[i]*(n+i);
 for(auto &x:p)x.v*=wa[x.s-lo]*wb[x.b];
 a[0]=1;for(int j=1;j<=k;j++)a[j]=j*a[j-1];
 int E=0,base=-1;Z L=0,H=0,tmp;
 unsigned long Mround=(unsigned long)(k+2)*(n+S+1);
 // Before the first rescaling the recurrence is integral. Afterwards
 // every rounded lower mantissa is >=2^(prec-1): a[j]>=a[0].
 // Each operation contributes at most 1+2^(1-prec) relative error.
 // (1+x)^M <= 1/(1-Mx) <= 1+2Mx for Mx<=1/2.
 if(mpz_class(2*Mround)>(Z(1)<<(prec-1)))return 4;
 for(int t=0;t<=n+S;t++){
   if(t){
     a[0]=k*a[1];
     for(int j=1;j<k;j++){
       auto z=a[j].get_mpz_t();
       mpz_mul_ui(z,a[j+1].get_mpz_t(),(unsigned long)t*(k-j));
       if(E)mpz_fdiv_q_ui(z,z,t+j);else mpz_divexact_ui(z,z,t+j);
       mpz_addmul_ui(z,a[j-1].get_mpz_t(),j);
     }
     a[k]=k*a[k-1];
     if(t%8==0){
       int sh=(int)mpz_sizeinbase(a[0].get_mpz_t(),2)-prec;
       if(sh>0){for(auto &z:a)z>>=sh;E+=sh;}
     }
   }
   if(t<n+lo)continue;
   if(base<0)base=E;
   for(auto &x:p)if(t==n+x.s){
     Z w=x.v<<(E-base),h=a[x.j];
     if(E){tmp=h*(2*Mround);mpz_cdiv_q_2exp(tmp.get_mpz_t(),tmp.get_mpz_t(),prec-1);h+=tmp;}
     mpz_addmul(L.get_mpz_t(),w.get_mpz_t(),(w>=0?a[x.j]:h).get_mpz_t());
     mpz_addmul(H.get_mpz_t(),w.get_mpz_t(),(w>=0?h:a[x.j]).get_mpz_t());
   }
 }
 Z den=wa[-lo]*wb[0];mpz_fdiv_q(L.get_mpz_t(),L.get_mpz_t(),den.get_mpz_t());
 mpz_cdiv_q(H.get_mpz_t(),H.get_mpz_t(),den.get_mpz_t());
 if(L<=0||H<L)return 5;
 int sh=max(0,(int)mpz_sizeinbase(L.get_mpz_t(),2)-192);
 L>>=sh;mpz_cdiv_q_2exp(H.get_mpz_t(),H.get_mpz_t(),sh);
 cout<<base+sh<<" "<<L<<" "<<H<<endl;
}
'''
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"tail")
    subprocess.run(["g++","-x","c++","-","-O3","-std=c++17","-o",exe,"-lgmpxx","-lgmp"],
                   input=src,text=True,check=True)
    U=[]
    for s in range(19,23):
        budget=285-(time.monotonic()-start)
        if budget<1: break
        try:
            raw=subprocess.check_output([exe,str(s),str(11**6)],text=True,timeout=budget)
        except subprocess.TimeoutExpired:
            print("m=11 direct comparison incomplete at s =",s,flush=True)
            break
        e,l,h=map(int,raw.split())
        assert 0<l<=h
        U.append((e,l,h))
        print("m=11: s, binary exponent, lower mantissa, width:",s,e,l,h-l,flush=True)
    if len(U)==4:
        P=[]
        for (f,_,H),(e,l,h) in zip(U,U[1:]):
            assert e-f>=H.bit_length()
            P.append((e,l-1,h))
        (a,L,A),(b,M,B),(c,N,C)=P
        x,y=L*N,B**2
        g=y.bit_length()-x.bit_length()
        if x<<max(g,0)<y<<max(-g,0):g+=1
        e=2*b-a-c+g
        def scaled(x,y):
            return ((10**18*x)<<max(0,g))//(y<<max(0,-g))
        lower,upper=scaled(x,y),scaled(A*C,M**2)
        assert lower==upper and e>3 and upper<2*10**18
        print("m,k,e,floor(10^18 * 2^e * q):",11,21,e,lower,flush=True)
```
