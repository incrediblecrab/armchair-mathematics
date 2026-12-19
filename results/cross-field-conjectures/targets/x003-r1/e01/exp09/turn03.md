```python
# Joint interval cover of the continuous shape triangle and rotation chart.
# Compile the integer inner loop from stdin; no floating-point bound is used.
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
using namespace std;
using I = long long;
using W = __int128_t;
using V = array<I,3>;
using T = array<V,3>;
const I M=3*(1<<14), F=1<<18;
V add(V a,V b){for(int j=0;j<3;j++)a[j]+=b[j]; return a;}
V sub(V a,V b){for(int j=0;j<3;j++)a[j]-=b[j]; return a;}
V cross(V a,V b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
I dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
I floorq(W x,I d){return x>=0?I(x/d):-I((-x+d-1)/d);}
I ceilq(W x,I d){return -floorq(-x,d);}
I normup(V v){
    I n=dot(v,v),t=(I)sqrt((double)n);
    while(t*t<n)++t; while(t && (t-1)*(t-1)>=n)--t;
    return t;
}
struct Ball {V c; I rad,len;};
struct Shape {array<Ball,13>b;};
int dualid[4][4];
Shape shape(T t){
    V lo[13],hi[13]; T B[3];
    for(int s=0;s<13;s++){lo[s].fill(1LL<<55); hi[s].fill(-(1LL<<55));}
    auto put=[&](int s,V v,I d,I mul){
        for(int k=0;k<3;k++){
            W x=(W)v[k]*mul*F;
            lo[s][k]=min(lo[s][k],floorq(x,d)); hi[s][k]=max(hi[s][k],ceilq(x,d));
        }
    };
    for(int h=0;h<3;h++){
        auto [u,v,w]=t[h];
        B[h]={V{M,u-M,u},V{v,M,v-M},V{w-M,w,M}};
        for(int mask=1;mask<8;mask++){
            V x{}; for(int j=0;j<3;j++)if(mask>>j&1)x=add(x,B[h][j]);
            put(mask-1,x,M,1);
        }
    }
    // Degree-three Bernstein coefficients of both det and homogenized cofactors.
    // The rational vector belongs to the convex hull of coefficient ratios.
    for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(int k=j;k<3;k++){
        array<int,3> a{i,j,k}; I d=0; V h[4]{};
        do{
            auto &b=B[a[0]], &c=B[a[1]], &e=B[a[2]];
            d+=dot(b[0],cross(c[1],e[2]));
            for(int s=0;s<3;s++)h[s]=add(h[s],cross(b[(s+1)%3],c[(s+2)%3]));
        }while(next_permutation(a.begin(),a.end()));
        if(d<=0)throw runtime_error("nonpositive Bernstein denominator");
        for(int s=0;s<4;s++)for(int r=s+1;r<4;r++)
            put(dualid[s][r],sub(h[s],h[r]),d,M);
    }
    Shape S;
    for(int s=0;s<13;s++){
        V c,r;
        for(int i=0;i<3;i++){
            c[i]=(hi[s][i]+lo[s][i])/2;
            r[i]=max(hi[s][i]-c[i],c[i]-lo[s][i]);
        }
        S.b[s]={c,normup(r),normup(c)};
    }
    return S;
}
struct Face{array<int,4> p{},d{}; int np=0,nd=0;};
array<Face,25> faces;
int P(int m){return (m&8)?-(15^m):m;}
int D(int i,int j){return (i<j)?(dualid[i][j]+1):-(dualid[j][i]+1);}
void init(){
    int n=7,f=0;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)dualid[i][j]=n++;
    for(int m=1;m<8;m++){
        auto &g=faces[f++]; g.p[g.np++]=P(m);
        for(int i=0;i<4;i++)if(m>>i&1)
            for(int j=0;j<4;j++)if(!(m>>j&1))g.d[g.nd++]=D(i,j);
    }
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        auto &g=faces[f++];g.d[g.nd++]=D(i,j);
        for(int m=1;m<15;m++)if((m>>i&1)&&!(m>>j&1))g.p[g.np++]=P(m);
    }
    for(int i=0;i<4;i++)for(int l=0;l<4;l++)if(i!=l){
        auto &g=faces[f++];g.p[g.np++]=P(1<<i);g.p[g.np++]=P((1<<i)|(1<<l));
        for(int j=0;j<4;j++)if(j!=i&&j!=l)g.d[g.nd++]=D(i,j);
    }
    if(f!=25)abort();
}
bool outside(I a,V q){
    I h=0,s=0;for(I x:q){I l=max(0LL,abs(x)-1);h=max(h,l);s+=l;}
    return (a+h)*(a+h)>2*a*a || s>a;
}
int certify(const Shape &S,I a,V q){
    auto [x,y,z]=q; I n=a*a+dot(q,q);
    T R={V{n-2*(y*y+z*z),2*(x*y-a*z),2*(x*z+a*y)},
         V{2*(x*y+a*z),n-2*(x*x+z*z),2*(y*z-a*x)},
         V{2*(x*z-a*y),2*(y*z+a*x),n-2*(x*x+y*y)}};
    int pos[27]{},neg[27]{}; I u[2]={8*F,8*F};
    for(int s=0;s<13;s++){
        auto &b=S.b[s];
        I margin=n*(b.rad+(7*b.len+2*a-1)/(2*a)),l=0;
        int p=0,m=0;
        for(int j=0;j<3;j++){
            I v=dot(R[j],b.c);l+=abs(v);
            if(v>=margin)p|=1<<j;if(v<=-margin)m|=1<<j;
        }
        pos[14+s]=neg[12-s]=p;neg[14+s]=pos[12-s]=m;
        I upper=(l+n-1)/n+(7*b.rad+3)/4+(6*b.len+a-1)/a;
        u[s>=7]=min(u[s>=7],upper);
    }
    if(u[0]*u[1]<=3*F*F)return 1;
    auto orthant=[&](const array<int,4>&v,int k){
        if(k==1)return true;int p=7,m=7;
        for(int h=0;h<k;h++){p&=pos[13+v[h]];m&=neg[13+v[h]];}
        return (p|m)==7;
    };
    for(auto &g:faces)if(orthant(g.p,g.np)&&orthant(g.d,g.nd))return 2;
    return 0;
}
struct Node {T t;Shape s;};
map<I,Node> cache;
I counts[4]{},deep=0,vis=0;int maxs=0,maxr=0;
auto begin_time=chrono::steady_clock::now();
bool stopped=false;
void walk(I id,int sd,int rd,I a,V q){
    if(stopped)return;
    ++vis;
    if((vis&65535)==0 && chrono::steady_clock::now()-begin_time>chrono::seconds(228)){
        stopped=true;return;
    }
    if(outside(a,q)){counts[0]++;return;}
    auto &node=cache.at(id);int res=certify(node.s,a,q);
    maxs=max(sd,maxs);maxr=max(rd,maxr);
    if(res){counts[res]++;return;}
    if(sd>=10&&rd>=12){
        if(deep++==0){
            cout<<"first undecided shape vertices / "<<M<<": ";
            for(V v:node.t)cout<<"("<<v[0]<<","<<v[1]<<","<<v[2]<<") ";
            cout<<"rotation center and radius: ("<<q[0]<<","<<q[1]<<","<<q[2]<<")/"<<a<<" +/- 1/"<<a<<endl;
        }
        return;
    }
    if(rd<sd+2){
        for(I x:{-1,1})for(I y:{-1,1})for(I z:{-1,1})
            walk(id,sd,rd+1,2*a,{2*q[0]+x,2*q[1]+y,2*q[2]+z});
    }else{
        V mid[3];
        for(int i=0;i<3;i++)for(int k=0;k<3;k++)
            mid[i][k]=(node.t[(i+1)%3][k]+node.t[(i+2)%3][k])/2;
        for(int i=0;i<4;i++){
            I key=id*4+i;
            if(!cache.count(key)){
                T t=i<3?T{node.t[i],mid[(i+1)%3],mid[(i+2)%3]}:T{mid[0],mid[1],mid[2]};
                cache.emplace(key,Node{t,shape(t)});
            }
            walk(key,sd+1,rd,a,q);
        }
    }
}
int main(){
    init();
    T t={V{0,M,0},V{0,0,M},V{M/3,M/3,M/3}};
    cache.emplace(1,Node{t,shape(t)});
    walk(1,0,0,2,{0,0,0});
    cout<<"completed traversal="<<!stopped<<" visited="<<vis<<" outside="<<counts[0]
        <<" length="<<counts[1]<<" face="<<counts[2]<<" undecided="<<deep
        <<" shape_triangles="<<cache.size()<<" max_shape_depth="<<maxs<<" max_rotation_depth="<<maxr<<endl;
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc is None:
    print("No C++ compiler; joint cover not run.")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = str(Path(td)/"cover")
        subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                       input=src,text=True,check=True,timeout=40)
        subprocess.run([exe],check=True,timeout=245)
```
