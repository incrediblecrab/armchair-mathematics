```python
from itertools import product
from pathlib import Path
import tempfile, subprocess, shutil
import numpy as np

h,u,v=np.array([[1,1,1],[1,-1,0],[1,1,-2]])
H,U,V=2*np.outer(h,h),3*np.outer(u,u),np.outer(v,v)
M=np.array([[3,1,-2],[-2,3,1],[1,-2,3]])
C=np.array([[11,7,1],[1,11,7],[7,1,11]])
r=np.sqrt(19)/2
R0=M@(H+(U+V)/r)/12
for y,s,t in [((-.242623427,-.035271118,.075065311),1.947087549,1.647463809),
              ((.014358,-.256226,-.273148),1.927478,1.643918)]:
    x=np.array(y); a,b,c=x
    Q=((1-x@x)*np.eye(3)+2*np.outer(x,x)+2*np.array([[0,-c,b],[c,0,-a],[-b,a,0]]))/(1+x@x)
    B=Q@R0@(H+s*U+t*V)/6
    for A,cut in [(B,9),(np.linalg.inv(B).T,6)]:
        z=np.array([p for p in product(range(-3,4),repeat=3) if p>(0,0,0) and sum(k*k for k in p)<=cut])
        X=z@A.T; L=np.abs(X).sum(1)
        ix=L<L.min()+.00003
        print("active labels, physical vectors, minimum:",z[ix].tolist(),X[ix].round(5).tolist(),L.min(),flush=True)

# For D=B or B^{-T}, x=D z, g=sgn(x), seek y_i=D^{-T} w_i in
# orthant g with z.w_i=1, and g in cone(y_i). If g=sum a_i y_i,
# sum a_i=||x||_1 and 3=sum a_i||y_i||_1 >= ||x||_1 lambda(D^{-T}).
# Test cone membership in label space: D^T g must belong to cone(w_i).
src=r'''
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I=long long; using J=__int128_t;
using V=array<I,3>; using M=array<V,3>;
I dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V neg(V a){return {-a[0],-a[1],-a[2]};}
V cross(V a,V b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
V mul(const M& a,V x){return {dot(a[0],x),dot(a[1],x),dot(a[2],x)};}
I norm(V a){return abs(a[0])+abs(a[1])+abs(a[2]);}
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
struct Ctrl{M A; I N;};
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
struct Rat{I a,b;};
void upd(Rat& f,I a,I b){if(J(a)*f.b>J(b)*f.a)f={a,b};}
bool good(Rat f,Rat g){return J(f.a)*g.a<=3*J(f.b)*g.b;}
I cnt[16][5]{},worst=0;
V worstl{};I worstm=0,worstn=0;
int depth;
bool orth(V a,V g){return a[0]*g[0]>=0 && a[1]*g[1]>=0 && a[2]*g[2]>=0;}
struct Box{
    I d,D,m,n,mm,nn; Ctrl mid,ctrls[27];
    vector<V> cen[2];
    bool verify(const Label& z,int j,V g,bool plane){
        for(int a:{0,11})for(int b:{0,11}){
            V t=shape(z,D,m+a,n+b,j);
            for(const auto& q:ctrls){
                V y=mul(q.A,t);
                if(plane?dot(y,g)<0:!orth(y,g))return false;
            }
        }
        return true;
    }
    bool cone(int j,int idx){
        V z=L[j][idx].z, x=cen[j][idx],g;
        for(int k=0;k<3;k++)g[k]=x[k]<0?-1:1;
        vector<V> W;
        for(int i=0;i<(int)L[1-j].size();i++){
            V w=L[1-j][i].z; I sign=dot(w,z);
            if(abs(sign)!=1)continue;
            if(!orth(sign==1?cen[1-j][i]:neg(cen[1-j][i]),g))continue;
            if(sign<0)w=neg(w);
            if(verify(lab(w,1-j),1-j,g,false))W.push_back(w);
        }
        if(W.size()<3 || !verify(L[j][idx],j,g,false))return false;
        bool full=false;
        for(size_t a=0;a<W.size();a++)for(size_t b=0;b<a;b++){
            V f=cross(W[a],W[b]);if(f==V{})continue;
            bool pos=false,minus=false;
            for(V w:W){I t=dot(f,w);pos|=t>0;minus|=t<0;}
            full|=pos||minus;
            if(pos==minus)continue;
            if(minus)f=neg(f);
            if(!verify(lab(f,j),j,g,true))return false;
        }
        return full;
    }
};
void scan(int k,V l,I m,I n){
    I d=2LL<<k,D=16LL<<k,dist=0;
    for(I i:l){I t=max({0LL,i,-i-2});if(12*t>5*d)return;dist+=t;}
    if(dist>d || n>m+11 || 19*m*m>=24*D*D || 19*(n+11)*(n+11)<4*D*D)return;
    cnt[k][0]++;
    Box B; B.d=d;B.D=D;B.m=m;B.n=n;B.mm=2*m+11;B.nn=2*n+11;
    B.mid=ctrl(d,{l[0]+1,l[1]+1,l[2]+1});
    int sel[2]{};I low[2];Rat f{0,1},g{0,1};
    for(int j=0;j<2;j++){
        low[j]=1LL<<62;
        for(int i=0;i<(int)L[j].size();i++){
            V x=mul(B.mid.A,shape(L[j][i],2*D,B.mm,B.nn,j));
            B.cen[j].push_back(x);
            I s=norm(x);if(s<low[j]){sel[j]=i;low[j]=s;}
        }
    }
    struct End{V p,w;I dp,dw;};End es[4];int ne=0;
    for(int a:{0,11})for(int b:{0,11}){
        I s=m+a,t=n+b;
        es[ne++]={shape(L[0][sel[0]],D,s,t,0),shape(L[1][sel[1]],D,s,t,1),12*D,114*s*t};
    }
    bool wgood=true;
    for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){
        auto q=ctrl(d,{l[0]+a,l[1]+b,l[2]+c},{a==1,b==1,c==1});
        B.ctrls[9*a+3*b+c]=q;
        if(!wgood && k<depth)continue;
        for(const auto& e:es){
            upd(f,norm(mul(q.A,e.p)),q.N*e.dp);upd(g,norm(mul(q.A,e.w)),q.N*e.dw);
        }
        wgood=good(f,g);
    }
    if(wgood){cnt[k][1]++;return;}
    if(k>=3){
        J rhs=3*J(12*2*D*B.mid.N)*(114*B.mm*B.nn*B.mid.N);
        for(int j:{0,1}){
            auto tryone=[&](int i){return J(norm(B.cen[j][i]))*low[1-j]<=rhs && B.cone(j,i);};
            if(tryone(sel[j])){cnt[k][2]++;return;}
            for(int i=0;i<(int)L[j].size();i++)
                if(i!=sel[j] && tryone(i)){cnt[k][2]++;return;}
        }
    }
    if(k==depth){
        cnt[k][3]++;
        J den=J(f.b)*g.b;I ub=(1000000*J(f.a)*g.a+den-1)/den;
        if(ub>worst){worst=ub;worstl=l;worstm=m;worstn=n;}
        return;
    }
    for(int x=0;x<2;x++)for(int y=0;y<2;y++)for(int z=0;z<2;z++)
    for(int a:{0,11})for(int b:{0,11})
        scan(k+1,{2*l[0]+2*x,2*l[1]+2*y,2*l[2]+2*z},2*m+a,2*n+b);
}
int main(int argc,char** argv){
    depth=atoi(argv[1]);
    for(int j=0;j<2;j++)for(I x=-3;x<=3;x++)for(I y=-3;y<=3;y++)for(I z=-3;z<=3;z++){
        V v{x,y,z}; if(v>V{} && dot(v,v)<=(j?6:9))L[j].push_back(lab(v,j));
    }
    scan(0,{-1,-1,-1},7,7);
    for(int k=0;k<=depth;k++)
        cout<<k<<" visited "<<cnt[k][0]<<" pair "<<cnt[k][1]<<" cone "<<cnt[k][2]<<" unresolved "<<cnt[k][3]<<"\n";
    cout<<"worst upper millionths "<<worst<<" cell "<<worstl[0]<<","<<worstl[1]<<","<<worstl[2]<<" m,n "<<worstm<<","<<worstn<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    cc=shutil.which("g++") or shutil.which("clang++")
    p=Path(td)/"split.cpp";p.write_text(src)
    exe=str(Path(td)/"split")
    subprocess.run([cc,"-std=c++17","-O3",str(p),"-o",exe],check=True)
    for dep,timeout in [(6,85),(8,175)]:
        try:
            cp=subprocess.run([exe,str(dep)],text=True,capture_output=True,check=True,timeout=timeout)
            print(cp.stdout,flush=True)
            if 'worst upper millionths 0 cell' in cp.stdout: break
        except subprocess.TimeoutExpired:
            print("Depth",dep,"unfinished; do not infer coverage.",flush=True)
            break
```
