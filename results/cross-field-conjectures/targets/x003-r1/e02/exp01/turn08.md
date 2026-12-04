```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
using namespace std;
using Z=int64_t;
using W=__int128_t;
using V=array<Z,3>;
struct I { Z l,h; };
using Box=array<I,5>;
constexpr Z F=8192;
Z fl(Z n,Z d){assert(d>0);return n/d-(n%d<0);}
Z ce(Z n,Z d){return -fl(-n,d);}
Z sq(Z x){return x*x;}
Z root(Z x){assert(x>=0);Z k=sqrt(double(x));while(W(k)*k<x)++k;
    while(k&&W(k-1)*(k-1)>=x)--k;return k;}
I add(I x,I y){return {x.l+y.l,x.h+y.h};}
I sc(Z n,I x){return {min(n*x.l,n*x.h),max(n*x.l,n*x.h)};}
I mul(I x,I y){Z p[]={x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h};
    return {fl(*min_element(p,p+4),F),ce(*max_element(p,p+4),F)};}
I divi(I x,I y){assert(y.l>0);
    return {fl(F*x.l,x.l<0?y.l:y.h),ce(F*x.h,x.h<0?y.h:y.l)};}
V neg(V a){return {-a[0],-a[1],-a[2]};}
V sub(V a,V b){return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
Z dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V cross(V a,V b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
struct Vec{V m,w,lab;Z eu,n;};
struct Shape{
    Box box;Vec v[2][13];I gram[2][3][3];bool ok=false;
    Shape(Box B):box(B){
        auto [a,b,c,r,s]=B; I zero{0,0},one{F,F};
        if(sq(r.h)+sq(a.h)<F*F||sq(s.h)*F*F<sq(r.l)*(F*F-sq(c.h)))return;
        array<I,3> basis[2][3];int idx=0;
        for(int i=0;i<2;i++)for(int j=-1;j<2;j++)for(int k=-1;k<2;k++){
            if(!i&&(j<0||(!j&&k<=0)))continue;
            I x=sc(i,one),y=sc(j,one),z=sc(k,one),g=add(y,sc(-i,a));
            array<I,3> t[]={{add(x,add(sc(j,a),sc(k,b))),mul(r,add(y,sc(k,c))),sc(k,s)},
                            {x,divi(g,r),divi(add(z,add(sc(-i,b),sc(-1,mul(c,g)))),s)}};
            for(int d=0;d<2;d++){
                Vec &p=v[d][idx];p.lab={i,j,k};p.n=0;
                for(int l=0;l<3;l++){I z=t[d][l];p.m[l]=z.l+z.h;
                    p.w[l]=z.h-z.l;p.n+=sq(max(-z.l,z.h));}
                if(!d&&p.n<F*F)return;
                p.eu=root(3*p.n);
                if(i*i+j*j+k*k==1)basis[d][i?0:j?1:2]=t[d];
            }
            idx++;
        }
        assert(idx==13);
        for(int d=0;d<2;d++){
            sort(v[d],v[d]+13,[](const Vec &a,const Vec &b){return a.n<b.n;});
            for(int i=0;i<3;i++)for(int j=i;j<3;j++){
                I g=zero;for(int k=0;k<3;k++)g=add(g,mul(basis[d][i][k],basis[d][j][k]));
                gram[d][i][j]=gram[d][j][i]=g;
            }
        }
        ok=true;
    }
    bool nonneg(int d,V a,V b)const{
        Z l=0;
        for(int i=0;i<3;i++)for(int j=i;j<3;j++){
            Z c=a[i]*b[j]+(i==j?0:a[j]*b[i]);
            l+=c*(c<0?gram[d][i][j].h:gram[d][i][j].l);
        }
        return l>=0;
    }
};
struct Rot{
    Z x,y,z,h,den,delta;V c[4],w[4];bool ok=true;
    Rot(Z xx,Z yy,Z zz,Z hh):x(xx),y(yy),z(zz),h(hh){
        Z v[]={max(Z(0),abs(x)-h),max(Z(0),abs(y)-h),max(Z(0),abs(z)-h)};
        for(Z t:v)if(t*t+2*F*t>F*F)ok=false;
        if(v[0]+v[1]+v[2]>F)ok=false;
        den=F*F+x*x+y*y+z*z; delta=ce(7*h,2);
        Z R[][3]={{den-2*(y*y+z*z),2*(x*y-F*z),2*(x*z+F*y)},
                  {2*(x*y+F*z),den-2*(x*x+z*z),2*(y*z-F*x)},
                  {2*(x*z-F*y),2*(y*z+F*x),den-2*(x*x+y*y)}};
        for(int j=0;j<4;j++)for(int k=0;k<3;k++){
            c[j][k]=(j&1?-1:1)*R[0][k]+(j&2?-1:1)*R[1][k]+R[2][k];
            w[j][k]=abs(c[j][k]);
        }
    }
    Z angular(const Vec &v,Z t)const{
        if(t<0)return t+ce(delta*v.eu,F);
        Z g=3*v.n-t*t;
        if(g<=0||W(sq(delta))*sq(t)>W(F*F)*g)return v.eu;
        return min(v.eu,t+ce(delta*root(g),F));
    }
};
struct Entry{V a;int s;};
bool triangle(const Shape &S,int side,V a,V b,V c){
    V r=cross(b,c),s=cross(c,a),t=cross(a,b),n;Z d=dot(a,r);
    if(!d)return false;
    for(int j=0;j<3;j++){
        Z z=r[j]+s[j]+t[j];if(z%d)return false;n[j]=z/d;
    }
    if(d<0)n=neg(n);
    return S.nonneg(1-side,r,n)&&S.nonneg(1-side,s,n)&&S.nonneg(1-side,t,n);
}
struct Goal{Z a,b;};
Z visited,trim[5];int remaining;Box leaf;array<Z,4> leafrot;
auto endtime=chrono::steady_clock::now();
bool exclude(const Shape &S,const Rot &R,Goal u){
    Z p=root(3*F*F),q=ce(F*p,S.box[4].l),target=u.a*F*F;
    Z projections[2][13][8];
    for(int i=0;i<13;i++){
        for(int d=0;d<2;d++){
            auto &v=S.v[d][i];auto &z=projections[d][i];
            Z best=0;
            for(int j=0;j<4;j++){
                Z m=dot(R.c[j],v.m),e=dot(R.w[j],v.w);
                z[j]=ce(m+e,2*R.den);z[7^j]=ce(-m+e,2*R.den);
                best=max({best,z[j],z[7^j]});
            }
            auto &bound=d?q:p;bound=min(bound,R.angular(v,best));
        }
        W a=p*u.b,b=q*u.b,n=u.a*F;
        if(p*q*u.b<=target||108*a*a*a*F*F<=19*n*n*n*S.box[3].l*S.box[4].l||
           108*b*b*b*S.box[3].h*S.box[4].h<=19*n*n*n*F*F){trim[0]++;return true;}
    }
    // Under strict violation, a label's maximizing sign must pass the
    // opposite-systole test. A unique remaining sign is therefore forced.
    Entry E[2][13];int count[2]{};
    for(int d=0;d<2;d++)for(int i=0;i<13;i++){
        int id=-1;
        for(int j=0;j<8;j++){
            if(R.angular(S.v[d][i],projections[d][i][j])*(d?p:q)*u.b>target){
                if(id>=0){id=-2;break;}id=j;
            }
        }
        if(id==-1){trim[0]++;return true;}
        if(id<0)continue;
        V a=S.v[d][i].lab;if(id>=4){id^=7;a=neg(a);}
        E[d][count[d]++]={a,id};
    }
    for(int d=0;d<2;d++)for(int i=0;i<count[d];i++)for(int j=0;j<i;j++){
        auto a=E[d][i],b=E[d][j];if(a.s!=b.s)continue;
        for(int k=0;k<j;k++){
            auto c=E[d][k];if(a.s==c.s&&triangle(S,d,a.a,b.a,c.a)){trim[1+d]++;return true;}
        }
    }
    for(int i=0;i<count[0];i++)for(int j=0;j<i;j++){
        auto a=E[0][i],b=E[0][j];
        if(a.s!=b.s||!S.nonneg(0,a.a,sub(a.a,b.a))||!S.nonneg(0,b.a,sub(b.a,a.a)))continue;
        for(int k=0;k<count[1];k++){
            auto c=E[1][k];Z u=dot(a.a,c.a);if(abs(u)!=1||dot(b.a,c.a)!=u)continue;
            for(int l=0;l<k;l++){
                auto e=E[1][l];if(c.s!=e.s||dot(a.a,e.a)!=u||dot(b.a,e.a)!=u)continue;
                if(S.nonneg(1,c.a,sub(c.a,e.a))&&S.nonneg(1,e.a,sub(e.a,c.a))){trim[3]++;return true;}
            }
        }
    }
    return false;
}
bool cover(const Shape &s,const Rot &r,Goal u,int depth){
    if(!r.ok||!s.ok){trim[4]++;return true;}
    if(++visited>remaining||(!(visited%2048)&&chrono::steady_clock::now()>endtime))return false;
    if(exclude(s,r,u))return true;
    leaf=s.box;leafrot={r.x,r.y,r.z,r.h};
    if(depth==0)return false;
    int k=0;Z w=0;
    for(int j=0;j<5;j++){
        Z a=(s.box[j].h-s.box[j].l)*(j>=3?2:1);
        if(a>w){w=a;k=j;}
    }
    if(4*r.h>=w&&r.h>=2){
        Z h=r.h/2;
        for(int i:{-1,1})for(int j:{-1,1})for(int k:{-1,1})
            if(!cover(s,Rot(r.x+i*h,r.y+j*h,r.z+k*h,h),u,depth-1))return false;
    }else{
        Z m=fl(s.box[k].l+s.box[k].h,2);
        if(m==s.box[k].l||m==s.box[k].h)return false;
        for(int i:{0,1}){
            Box b=s.box;if(i)b[k].l=m;else b[k].h=m;
            if(!cover(Shape(b),r,u,depth-1))return false;
        }
    }
    return true;
}
int main(){
    int lower[][5]={{12,-16,12,29,29},{12,-16,12,30,29},{12,-12,12,32,29}};
    int xyz[][3]={{13,-11,-7},{13,-11,-7},{-7,11,13}};
    endtime=chrono::steady_clock::now()+chrono::seconds(240);
    for(Goal u: {Goal{49,16},Goal{3,1},Goal{97,32}}){
        bool all=true;
        for(int id=0;id<3;id++){
            Box b;for(int j=0;j<5;j++){
                Z a=lower[id][j]*F/32;b[j]={a,a+(j>=3?1:4)*F/32};
            }
            Rot r(xyz[id][0]*F/32,xyz[id][1]*F/32,xyz[id][2]*F/32,F/32);
            fill(trim,trim+5,0);visited=0;remaining=(u.a==3?4000000:12000000);
            bool ok=cover(Shape(b),r,u,56);all&=ok;
            cout<<"target "<<u.a<<"/"<<u.b<<" previous residual pair "<<id+1
                <<" covered "<<ok<<" nodes "<<visited<<" cuts (length,triangle0,triangle1,segments,domain):";
            for(Z a:trim)cout<<" "<<a;cout<<endl;
            if(!ok){
                cout<<" last unresolved shape intervals /8192:";
                for(I v:leaf)cout<<" ["<<v.l<<","<<v.h<<"]";
                cout<<" quaternion center and radius /8192:";
                for(Z t:leafrot)cout<<" "<<t;cout<<endl;
            }
            if(chrono::steady_clock::now()>=endtime)return 0;
        }
        if(all&&u.a==49)cout<<"All residual pairs from turn 7 covered: global product <= 49/16."<<endl;
        else if(all)cout<<"Only the three specified coarse pairs are certified at this target."<<endl;
        if(all&&u.a==3)break;
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++")
if compiler is None:
    print("C++ compiler unavailable.")
else:
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        (path/"cover.cc").write_text(src)
        subprocess.run([compiler, "-std=c++17", "-O3", "cover.cc", "-o", "cover"],
                       cwd=d, check=True)
        subprocess.run([str(path/"cover")], cwd=d, check=True, timeout=260)
```
