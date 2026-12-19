```python
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import tempfile, subprocess, shutil
import sympy as sp

# Rebuild an off-axis split equality with no numerical optimization.
h,u,v=map(sp.Matrix,[(1,1,1),(1,-1,0),(1,1,-2)])
H,U,V=[a*a.T/a.dot(a) for a in (h,u,v)]
M=sp.Matrix([[3,1,-2],[-2,3,1],[1,-2,3]])
I=sp.eye(3)
def skew(v):
    x,y,z=v
    return sp.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
def rot(x):
    return ((1-x.dot(x))*I+2*x*x.T+2*skew(x))/(1+x.dot(x))
def labs(b):
    return [sp.Matrix(z) for z in product(range(-3,4),repeat=3)
            if z>(0,0,0) and sum(k*k for k in z)<=b]
Z,W=labs(9),labs(6)
k=sp.Rational(3,28)
tau=4*k/(1-38*k*k)
a=(1+38*k*k)/(3*(1-38*k*k))
g=sp.Matrix([-1,1,1])
# First apply a small rational quaternion near the observed basin.
Q=rot(sp.Matrix([-24,-4,7])/100)
A=Q*M*(H+sp.Rational(9,10)*U+tau*V)/2
x=A[:,2]; y=a*g
assert x.dot(x)==y.dot(y)
K=skew(x.cross(y))/x.dot(x)
S=I+K+K*K/(1+x.dot(y)/x.dot(x))
B=S*A
assert S.T*S==I and B[:,2]==y
for name,T,L in [('primal',B,Z),('dual',B.inv().T,W)]:
    lengths=[sum(abs(i) for i in T*z) for z in L]
    print('off-axis example',name,'min',min(lengths),'labels',
          [tuple(z) for z,c in zip(L,lengths) if c==min(lengths)],flush=True)
print('tau=t/r',tau,'s/r=9/10','a',a,'||Bh||1',sum(abs(i) for i in B*h),flush=True)

# Refine the continuous split bound. All enclosure decisions use integers.
# Trilinear interpolation on the 8 rotation vertices has x_i^2 error
# between 0 and 1 (chart width 2 in integer units). Thus the numerator
# error on coordinate i is <=2|v_i|, and the denominator error is <=3.
src=r'''
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <cmath>
using namespace std;
using I=long long; using J=__int128_t;
using V=array<I,3>; using Y=array<J,3>; using M=array<V,3>;
I dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
J ab(J x){return x<0?-x:x;}
I norm(V x){return abs(x[0])+abs(x[1])+abs(x[2]);}
V neg(V a){return {-a[0],-a[1],-a[2]};}
V mul(const M& m,V x){return {dot(m[0],x),dot(m[1],x),dot(m[2],x)};}
Y wide(const M& m,V x){
    Y y;
    for(int i=0;i<3;i++)y[i]=J(m[i][0])*x[0]+J(m[i][1])*x[1]+J(m[i][2])*x[2];
    return y;
}
const M P={{{3,1,-2},{-2,3,1},{1,-2,3}}},C={{{11,7,1},{1,11,7},{7,1,11}}};
struct Label{V z,h,u,v;};
Label lab(V z,int j){
    I a=2*(z[0]+z[1]+z[2]),b=3*(z[0]-z[1]),c=z[0]+z[1]-2*z[2];
    const M& A=j?C:P;
    return {z,mul(A,{a,a,a}),mul(A,{b,-b,0}),mul(A,{c,c,-2*c})};
}
V shape(const Label& k,I d,I m,I n,int j){
    I a=d,b=m,c=n;
    if(j){a=m*n;b=d*n;c=d*m;}
    V x;for(int i=0;i<3;i++)x[i]=a*k.h[i]+b*k.u[i]+c*k.v[i];
    return x;
}
struct Ctrl{M A;I N;};
Ctrl ctrl(I d,V x){
    I s=dot(x,x); M A{};
    for(int i=0;i<3;i++){
        int j=(i+1)%3,k=(i+2)%3;
        A[i][i]=d*d-s+2*x[i]*x[i];
        A[i][j]=2*(x[i]*x[j]-d*x[k]); A[j][i]=2*(x[i]*x[j]+d*x[k]);
    }
    return {A,d*d+s};
}
vector<Label> L[2];
const I F=1LL<<30;
struct Ray{int a,b;};
vector<Ray> rays;
using Mask=unsigned long long;
struct Rect{
    J a=J(1)<<120,b=-a,c=a,d=b;
    void put(J x,J y,J ex,J ey){
        a=min(a,x-ex); b=max(b,x+ex); c=min(c,y-ey); d=max(d,y+ey);
    }
    J minlin(int i,int j)const{return i*(i<0?b:a)+j*(j<0?d:c);}
};
struct Box{
    I D,m,n;Ctrl mid,q[8]; V signs[2][64]; double costs[2][64];int sel[2]{};
    void init(){
        for(int j:{0,1}){
            double best=1e100;
            for(int i=0;i<(int)L[j].size();i++){
                auto x=wide(mid.A,shape(L[j][i],2*D,2*m+11,2*n+11,j));
                for(int k=0;k<3;k++)signs[j][i][k]=x[k]<0?-1:1;
                double z=(double)(ab(x[0])+ab(x[1])+ab(x[2]))/mid.N/
                        (j?114.*(2*m+11)*(2*n+11):24.*D);
                costs[j][i]=z;if(z<best){best=z;sel[j]=i;}
            }
        }
    }
    I upper(int j,int i)const{
        I ub=0;
        for(int s:{0,11})for(int t:{0,11}){
            V v=shape(L[j][i],D,m+s,n+t,j);
            I den=j?114*(m+s)*(n+t):12*D,err=2*norm(v);
            for(auto& c:q){
                Y y=wide(c.A,v);
                J num=(ab(y[0])+ab(y[1])+ab(y[2])+err)*F;
                J bot=J(c.N-3)*den;
                if(num>J(ub)*bot)ub=(I)((num+bot-1)/bot);
            }
        }
        return ub;
    }
    bool rect(const Label& z,int j,V g,bool dual,Rect& R)const{
        for(int s:{0,11})for(int t:{0,11}){
            V v=shape(z,D,m+s,n+t,j);
            V e{2*abs(v[0]),2*abs(v[1]),2*abs(v[2])};
            for(auto& c:q){
                Y y=wide(c.A,v);
                for(int k=0;k<3;k++){y[k]*=g[k];if(y[k]<e[k])return false;}
                if(dual)
                    R.put(2*y[0]-y[1]-y[2],2*y[1]-y[0]-y[2],
                          2*e[0]+e[1]+e[2],2*e[1]+e[0]+e[2]);
                else R.put(y[0]-y[2],y[1]-y[2],e[0]+e[2],e[1]+e[2]);
            }
        }
        return true;
    }
    bool direction(int j,int i)const{
        V z=L[j][i].z,g=signs[j][i];
        Rect X;
        if(!rect(L[j][i],j,g,false,X))return false;
        Mask left=0;
        for(unsigned b=0;b<64;b++){
            Ray p=rays[b],s=rays[(b+1)%64];
            if(X.minlin(p.b,-p.a)<=0 && X.minlin(-s.b,s.a)<=0)left|=1ULL<<b;
        }
        for(int id=0;id<(int)L[1-j].size();id++){
            V w=L[1-j][id].z;I sign=dot(z,w);
            if(abs(sign)!=1)continue;
            bool ok=true;
            for(int k=0;k<3;k++)if(g[k]!=sign*signs[1-j][id][k])ok=false;
            if(!ok)continue;
            if(sign<0)w=neg(w);
            Rect YR;
            if(!rect(lab(w,1-j),1-j,g,true,YR))continue;
            Mask tested=left;
            while(tested){
                int b=__builtin_ctzll(tested);tested&=tested-1;
                Ray p=rays[b],s=rays[(b+1)%64];
                if(YR.minlin(p.a,p.b)>=0 && YR.minlin(s.a,s.b)>=0)left&=~(1ULL<<b);
            }
            if(!left)return true;
        }
        return false;
    }
};
I cnt[18][5]{},worst=0,threshold;int dep;
void scan(int k,V l,I m,I n){
    I d=2LL<<k,D=16LL<<k,dist=0;
    for(I i:l){I t=max({0LL,i,-i-2});if(12*t>5*d)return;dist+=t;}
    if(dist>d || n>m+11 || 19*m*m>=24*D*D || 19*(n+11)*(n+11)<4*D*D)return;
    cnt[k][0]++;
    Box B;B.D=D;B.m=m;B.n=n;
    B.mid=ctrl(d,{l[0]+1,l[1]+1,l[2]+1});
    for(int a:{0,1})for(int b:{0,1})for(int c:{0,1})
        B.q[4*a+2*b+c]=ctrl(d,{l[0]+2*a,l[1]+2*b,l[2]+2*c});
    B.init();
    I ub[2]={B.upper(0,B.sel[0]),B.upper(1,B.sel[1])};
    auto limit=[&](){return (I)((J(1000000)*ub[0]*ub[1]+J(F)*F-1)/(J(F)*F));};
    I lim=limit();
    if(lim<=threshold){cnt[k][1]++;return;}
    if(k>=3){
        for(int j:{0,1}){
            if(B.direction(j,B.sel[j])){cnt[k][2]++;return;}
            for(int i=0;i<(int)L[j].size();i++){
                if(i==B.sel[j] || B.costs[j][i]*B.costs[1-j][B.sel[1-j]]>3.001)continue;
                if(B.direction(j,i)){cnt[k][2]++;return;}
                ub[j]=min(ub[j],B.upper(j,i));
            }
            if((lim=limit())<=threshold){cnt[k][1]++;return;}
        }
    }
    if(k==dep){cnt[k][3]++;worst=max(worst,lim);return;}
    for(int x:{0,1})for(int y:{0,1})for(int z:{0,1})for(int a:{0,11})for(int b:{0,11})
        scan(k+1,{2*l[0]+2*x,2*l[1]+2*y,2*l[2]+2*z},2*m+a,2*n+b);
}
int main(int argc,char** argv){
    dep=atoi(argv[1]);threshold=atoll(argv[2]);
    for(int j:{0,1})for(I a=-3;a<=3;a++)for(I b=-3;b<=3;b++)for(I c=-3;c<=3;c++){
        V z{a,b,c};if(z>V{} && dot(z,z)<=(j?6:9))L[j].push_back(lab(z,j));
    }
    for(int b=-8;b<8;b++)rays.push_back({8,b});
    for(int a=8;a>-8;a--)rays.push_back({a,8});
    for(int b=8;b>-8;b--)rays.push_back({-8,b});
    for(int a=-8;a<8;a++)rays.push_back({a,-8});
    scan(0,{-1,-1,-1},7,7);
    for(int k=0;k<=dep;k++)if(cnt[k][0])
        cout<<k<<" visited "<<cnt[k][0]<<" pair "<<cnt[k][1]<<" direction "<<cnt[k][2]<<" unresolved "<<cnt[k][3]<<"\n";
    cout<<"split global bound in millionths "<<max(worst,threshold)<<" worst residual "<<worst<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    cc=shutil.which("g++") or shutil.which("clang++")
    p=Path(td)/"split.cpp";p.write_text(src)
    exe=str(Path(td)/"split")
    subprocess.run([cc,"-O3","-std=c++17",str(p),"-o",exe],check=True)
    for dep,threshold,secs in [(9,3000000,90),(13,3000100,175)]:
        try:
            cp=subprocess.run([exe,str(dep),str(threshold)],text=True,capture_output=True,check=True,timeout=secs)
            print(cp.stdout,flush=True)
            if threshold==3000000 and 'worst residual 0' in cp.stdout: break
        except subprocess.TimeoutExpired:
            print("No completed bound for depth",dep,flush=True)
```
