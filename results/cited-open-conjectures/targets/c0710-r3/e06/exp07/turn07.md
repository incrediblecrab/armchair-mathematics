```python
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from sympy import factorint

# Search above 10^14 with NO upper bound on q or D, instead bounding
# the first interior root's curvature defect r = w*i - b*D.
# If the second defect is t = w*j - c*D, write A_b=b(w-b), A_c=c(w-c).
# The two interior-square equations give
#   d*D^2 = 2(c-b)*r*t*D + r*t*(t-r),  d=A_c*r-A_b*t.
# Since 0<r,t<D and b<c, d>0. Thus t<A_c*r/A_b.
# Also q=D*i*(D-i)/r <= D^3/(4r), giving a lower bound on D.
# Together these bound d from above and leave a short exact search for t.
src = r"""
#include <bits/stdc++.h>
using namespace std;
using L=int64_t; using Z=__int128_t;
constexpr L Q=100000000000000LL;
constexpr int RMAX=7500, M=45045;
bool qr[M], qr256[256];
struct Shape{int w,b,c,A,C;};
vector<Shape> shapes;
L tested=0, reconstructed=0, primitive=0;
Z gz(Z a,Z b){while(b){Z r=a%b;a=b;b=r;}return a;}
bool run(Shape k,int r,L dmin,L qmin,bool control){
    auto [w,b,c,A,C]=k;
    L tmax=(L(C)*r-1)/A;
    L dmax=L(2*(c-b)+1)*r*tmax/dmin;
    L tmin=max<L>(1,(L(C)*r-dmax+A-1)/A);
    bool found=false;
    for(L t=tmin;t<=tmax;t++){
        ++tested;
        L d=L(C)*r-A*t, rt=L(r)*t,K=(c-b)*rt;
        Z disc=Z(K)*K+Z(d)*rt*(t-r);
        if(disc<0||!qr256[int(disc&255)]||!qr[int(disc%M)])continue;
        L v=sqrtl((long double)disc);
        while(Z(v)*v>disc)--v;
        while(Z(v+1)*(v+1)<=disc)++v;
        if(Z(v)*v!=disc || (K+v)%d)continue;
        // The large quadratic root is mandatory: d*D>K since |t-r|<D.
        L D=(K+v)/d;
        if(D<=max<L>(r,t) || D<=dmin || (b*D+r)%w || (c*D+t)%w)continue;
        L i=(b*D+r)/w,j=(c*D+t)/w;
        if(!(0<i && i<j && j<D))continue;
        Z num=Z(D)*i*(D-i);
        if(num%r)continue;
        Z q=num/r;
        if(q<=qmin || w*q%D)continue;
        Z twice=w*q/D-D;
        if(twice<0 || twice%2)continue;
        Z x=twice/2;
        assert(Z(i)*(2*x+i)==b*q && Z(j)*(2*x+j)==c*q);
        if(64*Z(D)*D>221*q)continue;
        int pos=x/D>=7?7:int(x/D);
        if((8*w-221)*(2*x+D)>(16*pos-56)*Z(w)*D)continue;
        ++reconstructed;
        if(gz(x,q)!=1)continue;
        ++primitive;
        if(control){
            if(D==8484 && i==1488 && j==3710 && q==306662664 && x==411437)found=true;
        }else cout<<"seed "<<w<<" "<<b<<" "<<c<<" "<<D<<" "<<i<<" "<<j<<"\n";
    }
    return found;
}
int main(){
    for(int k=0;k<M;k++)qr[L(k)*k%M]=true;
    for(int k=0;k<256;k++)qr256[k*k%256]=true;
    assert(run({23,4,10,4*19,10*13},288,7000,300000000,true));
    tested=reconstructed=primitive=0;
    for(int w=3;w<=51;w++)for(int b=1;b<w-1;b++)for(int c=b+1;c<w;c++)
        shapes.push_back({w,b,c,b*(w-b),c*(w-c)});
    auto start=chrono::steady_clock::now();
    for(int r=1;r<=RMAX;r++){
        Z n=4*Z(Q)*r;L dmin=cbrtl((long double)n);
        while(Z(dmin)*dmin*dmin>n)--dmin;
        while(Z(dmin+1)*(dmin+1)*(dmin+1)<=n)++dmin;
        for(auto k:shapes)run(k,r,dmin,Q,false);
        if(r==RMAX || (r%20==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>185)){
            cout<<"finished_first_defect "<<r<<" curvature_pairs "<<tested
                <<" reconstructed "<<reconstructed<<" primitive "<<primitive<<"\n";break;
        }
    }
}
"""
with TemporaryDirectory() as d:
    exe = str(Path(d)/"defect_join")
    subprocess.run(["g++","-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    lines = subprocess.check_output([exe],text=True).splitlines()

def hits(a,q):
    return [(k,isqrt(v)) for k in range(222)
            if (v:=a+k*q)>=0 and isqrt(v)**2==v]

seeds, moduli = set(), set()
for line in lines:
    if not line.startswith("seed "):
        print(line)
        continue
    w,b,c,D,i,j=map(int,line.split()[1:])
    r=w*i-b*D
    q,rem=divmod(D*i*(D-i),r)
    assert rem==0 and q>10**14
    x,rem=divmod(w*q-D**2,2*D)
    assert rem==0 and gcd(x,q)==1
    assert [s*(2*x+s)//q for s in (i,j,D)]==[b,c,w]
    assert all(s*(2*x+s)%q==0 for s in (i,j,D))
    primes=set().union(*(factorint(v) for v in (i,D-i,D)))
    u=q
    for p in primes:
        while u%p==0:
            u//=p
    assert u==1
    e=(q&-q).bit_length()-1
    bits=sum(p!=2 and q%p==0 for p in primes)+max(0,min(2,e-1))
    if bits>=5:
        seeds.add((q,x,w))
        moduli.add(q)

windows=0
best=None
for q,x,w in sorted(seeds):
    low=w-221
    pref=[0]
    for k in range(low,222):
        v=x*x+k*q
        pref.append(pref[-1]+int(v>=0 and isqrt(v)**2==v))
    for j in range(1-low):
        windows+=1
        n=pref[j+222]-pref[j]
        a=x*x+(low+j)*q
        if best is None or n>best[0]:
            best=(n,q,a)
        if n>=25:
            print("WIN",222,q,a,hits(a,q),"benchmark",hits(1,24))
            raise SystemExit
print("above 10^14: distinct moduli, endpoint seeds, windows with multiplicity:",
      len(moduli),len(seeds),windows)
if moduli:
    print("modulus range:",min(moduli),max(moduli))
    print("best (hits,q,a) and index:root:",best,hits(best[2],best[1]))
```
