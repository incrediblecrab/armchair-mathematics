```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# Cover continuous rotation/shape boxes, rather than sampling more rotations.
# Rational quadratic Bernstein control matrices enclose every rotation in a box.
src = r'''
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I=long long;
using J=__int128_t;
using V=array<I,3>;
using M=array<V,3>;
V mul(const M& a,const V& x){
    V y{}; for(int i=0;i<3;i++)for(int j=0;j<3;j++)y[i]+=a[i][j]*x[j];
    return y;
}
I norm(V x){return abs(x[0])+abs(x[1])+abs(x[2]);}
const M P={{{3,1,-2},{-2,3,1},{1,-2,3}}}, C={{{11,7,1},{1,11,7},{7,1,11}}};
struct Label {V z, h,u,v;};
Label lab(V z,const M& A){
    I a=2*(z[0]+z[1]+z[2]),b=3*(z[0]-z[1]),c=z[0]+z[1]-2*z[2];
    return {z,mul(A,{a,a,a}),mul(A,{b,-b,0}),mul(A,{c,c,-2*c})};
}
V shape(const Label& k,I d,I m,I n,bool dual){
    I a=d,b=m,c=n;
    if(dual){a=m*n;b=d*n;c=d*m;}
    V x;for(int i=0;i<3;i++)x[i]=a*k.h[i]+b*k.u[i]+c*k.v[i];
    return x;
}
struct Ctrl {M A; I N;};
Ctrl ctrl(I d,V x,V err={}){
    V sq;I S=0;
    for(int i=0;i<3;i++){sq[i]=x[i]*x[i]-err[i];S+=sq[i];}
    M A{};
    for(int i=0;i<3;i++){
        int j=(i+1)%3,k=(i+2)%3;
        A[i][i]=d*d-S+2*sq[i];
        A[i][j]=2*(x[i]*x[j]-d*x[k]); A[j][i]=2*(x[i]*x[j]+d*x[k]);
    }
    return {A,d*d+S};
}
vector<Label> L[2];
array<Label,3> units;
struct Rat {I a,b;};
void upd(Rat& f,I a,I b){if(J(a)*f.b>J(b)*f.a)f={a,b};}
bool good(Rat f,Rat g){return J(f.a)*g.a<=3*J(f.b)*g.b;}
int mode,depth;
I cnt[16][5]{},worst=0;
V worstl{};I worstm=0,worstn=0;
void scan(int k,V l,I m,I n){
    I d=2LL<<k,D=16LL<<k,b=mode==2?8:11;
    I dist=0;
    for(I i:l){I t=max({0LL,i,-i-2});if(12*t>5*d)return;dist+=t;}
    if(dist>d || (mode==1 && n>m+b))return;
    cnt[k][0]++;
    auto mid=ctrl(d,{l[0]+1,l[1]+1,l[2]+1});
    I mm=2*m+b,nn=mode==0?mm:mode==2?2*D:2*n+b;
    int sel[2]{};
    for(int j=0;j<2;j++){
        I best=1LL<<62;
        for(int i=0;i<(int)L[j].size();i++){
            I score=norm(mul(mid.A,shape(L[j][i],2*D,mm,nn,j)));
            if(score<best){best=score;sel[j]=i;}
        }
    }
    struct End {V p,w;array<V,3> cols;I dp,dw;};
    End e[4];int ne=0;
    for(int i=0;i<=1;i++)for(int j=0;j<=(mode==1);j++){
        I S=m+i*b,T=mode==0?S:mode==2?D:n+j*b;
        auto& a=e[ne++];
        a.p=shape(L[0][sel[0]],D,S,T,0);a.dp=12*D;
        a.w=shape(L[1][sel[1]],D,S,T,1);a.dw=114*S*T;
        for(int t=0;t<3;t++)a.cols[t]=shape(units[t],D,S,T,1);
    }
    V sg=mul(mid.A,{1,1,1});for(auto& u:sg)u=u<0?-1:1;
    Rat f{0,1},g{0,1};bool cap=true;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int t=0;t<3;t++){
        auto q=ctrl(d,{l[0]+i,l[1]+j,l[2]+t},{i==1,j==1,t==1});
        for(int a=0;a<ne;a++){
            const auto& E=e[a];
            upd(f,norm(mul(q.A,E.p)),q.N*E.dp);
            upd(g,norm(mul(q.A,E.w)),q.N*E.dw);
            if(cap)for(V c:E.cols){
                auto v=mul(q.A,c);
                if(v[0]*sg[0]<0 || v[1]*sg[1]<0 || v[2]*sg[2]<0){cap=false;break;}
            }
        }
        if(k<depth && !cap && !good(f,g))goto split;
    }
    // When all dual columns share an orthant, their norms sum to ||Qh||_1:
    // B^{-T}h = Bh = Qh, so the product is at most ||Qh||_1^2/3 <= 3.
    if(cap){cnt[k][1]++;return;}
    if(good(f,g)){cnt[k][2]++;return;}
    if(k==depth){
        cnt[k][3]++;
        J den=J(f.b)*g.b;
        I ub=(J(1000000)*f.a*g.a+den-1)/den;
        if(ub>worst){worst=ub;worstl=l;worstm=m;worstn=n;}
        return;
    }
    split:
    for(int x=0;x<2;x++)for(int y=0;y<2;y++)for(int z=0;z<2;z++)
    for(int a=0;a<2;a++)for(int b2=0;b2<=(mode==1);b2++)
        scan(k+1,{2*l[0]+2*x,2*l[1]+2*y,2*l[2]+2*z},2*m+a*b,
             mode==0?2*m+a*b:mode==2?2*D:2*n+b2*b);
}
int main(int argc,char** argv){
    mode=atoi(argv[1]);depth=atoi(argv[2]);
    for(int j=0;j<2;j++)for(I x=-3;x<=3;x++)for(I y=-3;y<=3;y++)for(I z=-3;z<=3;z++){
        V v{x,y,z}; if(v>V{} && x*x+y*y+z*z<=(j?6:9))L[j].push_back(lab(v,j?C:P));
    }
    for(int i=0;i<3;i++){V z{};z[i]=1;units[i]=lab(z,C);}
    scan(0,{-1,-1,-1},mode==2?8:7,mode==2?16:7);
    for(int k=0;k<=depth;k++)
        cout<<k<<" visited "<<cnt[k][0]<<" orthant "<<cnt[k][1]<<" witness "<<cnt[k][2]<<" unresolved leaves "<<cnt[k][3]<<"\n";
    cout<<"unresolved upper (millionths) "<<worst<<" worst cell "<<worstl[0]<<","<<worstl[1]<<","<<worstl[2]<<" m,n "<<worstm<<","<<worstn<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    cc = shutil.which('g++') or shutil.which('clang++')
    if cc is None:
        print("No C++ compiler for the exact continuous-box check")
    else:
        p = Path(td)/'cover.cpp'; p.write_text(src)
        exe = str(Path(td)/'cover')
        subprocess.run([cc,'-O3','-std=c++17',str(p),'-o',exe],check=True)
        for name,mode,depth in [('axial',0,8),('flip',2,8),('split',1,5)]:
            print(name,'depth',depth,flush=True)
            try:
                cp=subprocess.run([exe,str(mode),str(depth)],capture_output=True,
                                  text=True,check=True,timeout=82)
                print(cp.stdout,flush=True)
            except subprocess.TimeoutExpired:
                print('budget exhausted; no coverage claim for this run',flush=True)
```
