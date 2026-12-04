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
#include <vector>
using namespace std;
using Z=int64_t;
using W=__int128_t;
using V=array<Z,3>;
struct I{Z l,h;};
using Box=array<I,5>;
constexpr Z F=8192;
Z fl(Z n,Z d){assert(d>0);return n/d-(n%d<0);}
Z ce(Z n,Z d){return -fl(-n,d);}
Z sq(Z x){return x*x;}
Z rt(Z n){assert(n>=0);Z k=sqrt(double(n));while(k*k<n)++k;
    while(k&&(k-1)*(k-1)>=n)--k;return k;}
Z crt(Z n){Z k=cbrt(double(n));while(k*k*k<n)++k;
    while(k&&(k-1)*(k-1)*(k-1)>=n)--k;return k;}
I add(I x,I y){return {x.l+y.l,x.h+y.h};}
I sc(Z n,I x){return {min(n*x.l,n*x.h),max(n*x.l,n*x.h)};}
I mul(I x,I y){Z p[]={x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h};
    return {fl(*min_element(p,p+4),F),ce(*max_element(p,p+4),F)};}
I divi(I x,I y){return {fl(F*x.l,x.l<0?y.l:y.h),ce(F*x.h,x.h<0?y.h:y.l)};}
V neg(V a){return {-a[0],-a[1],-a[2]};}
V sub(V a,V b){return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
Z dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V cross(V a,V b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
struct Goal{Z a,b;};
struct Vec{V m,w,lab;Z n,e,eu;};
struct Shape{
    Box box;Vec v[2][13];I gram[2][3][3];bool valid=false;Z cap[2];
    Shape(Box B):box(B){
        auto [a,b,c,r,s]=B;I one{F,F};
        if(sq(r.h)+sq(a.h)<F*F||sq(s.h)*F*F<sq(r.l)*(F*F-sq(c.h)))return;
        Z num=108*r.h*s.h*F;
        cap[0]=min(rt(3*F*F),crt(ce(num,19)));
        W numerator=W(108)*F*F*F*F*F;
        Z denominator=19*r.l*s.l;
        cap[1]=min(ce(F*rt(3*F*F),s.l),crt(Z((numerator+denominator-1)/denominator)));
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
                p.e=rt(p.n);p.eu=rt(3*p.n);
                if(i*i+j*j+k*k==1)basis[d][i?0:j?1:2]=t[d];
            }
            idx++;
        }
        assert(idx==13);
        for(int d=0;d<2;d++){
            sort(v[d],v[d]+13,[](const Vec &a,const Vec &b){return a.n<b.n;});
            for(int i=0;i<3;i++)for(int j=i;j<3;j++){
                I g{0,0};for(int k=0;k<3;k++)g=add(g,mul(basis[d][i][k],basis[d][j][k]));
                gram[d][i][j]=gram[d][j][i]=g;
            }
        }
        valid=true;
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
    Z x,y,z,h,den,delta,spread;V row[3],wrow[3],c[4],w[4];bool valid=true;
    Rot(Z xx,Z yy,Z zz,Z hh):x(xx),y(yy),z(zz),h(hh){
        Z low[]={max(Z(0),abs(x)-h),max(Z(0),abs(y)-h),max(Z(0),abs(z)-h)};
        for(Z t:low)if(t*t+2*F*t>F*F)valid=false;
        if(low[0]+low[1]+low[2]>F)valid=false;
        den=F*F+x*x+y*y+z*z;
        delta=min(ce(7*h,2),ce(2*F*rt(3*h*h),rt(den)-1));
        spread=ce(2*den*delta,F);
        row[0]={den-2*(y*y+z*z),2*(x*y-F*z),2*(x*z+F*y)};
        row[1]={2*(x*y+F*z),den-2*(x*x+z*z),2*(y*z-F*x)};
        row[2]={2*(x*z-F*y),2*(y*z+F*x),den-2*(x*x+y*y)};
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)wrow[i][j]=abs(row[i][j]);
        for(int j=0;j<4;j++)for(int k=0;k<3;k++){
            c[j][k]=(j&1?-1:1)*row[0][k]+(j&2?-1:1)*row[1][k]+row[2][k];
            w[j][k]=abs(c[j][k]);
        }
    }
    Z angular(const Vec &v,Z t)const{
        assert(t>=0);
        Z g=3*v.n-t*t;
        if(g<=0||W(sq(delta))*sq(t)>W(F*F)*g)return v.eu;
        return min(v.eu,t+ce(delta*rt(g),F));
    }
};
struct E{V a;int sign;};
E groupentry(V a,int id){return id<4?E{a,id}:E{neg(a),id^7};}
bool witness(const Shape &s,E e[2][13],int count[2]){
    for(int d=0;d<2;d++)for(int i=2;i<count[d];i++)for(int j=1;j<i;j++){
        auto a=e[d][i],b=e[d][j];if(a.sign!=b.sign)continue;
        V t=cross(a.a,b.a);
        for(int k=0;k<j;k++){
            auto c=e[d][k];if(a.sign!=c.sign)continue;
            Z D=dot(t,c.a);if(!D)continue;
            V r=cross(b.a,c.a),q=cross(c.a,a.a),n;bool integral=true;
            for(int l=0;l<3;l++){
                Z z=r[l]+q[l]+t[l];if(z%D){integral=false;break;}n[l]=z/abs(D);
            }
            if(integral&&s.nonneg(1-d,r,n)&&s.nonneg(1-d,q,n)&&s.nonneg(1-d,t,n))
                return true;
        }
    }
    for(int i=0;i<count[0];i++)for(int j=0;j<i;j++){
        auto a=e[0][i],b=e[0][j];
        if(a.sign!=b.sign||!s.nonneg(0,a.a,sub(a.a,b.a))||!s.nonneg(0,b.a,sub(b.a,a.a)))continue;
        for(int k=0;k<count[1];k++){
            auto c=e[1][k];Z u=dot(a.a,c.a);if(abs(u)!=1||dot(b.a,c.a)!=u)continue;
            for(int l=0;l<k;l++){
                auto t=e[1][l];if(c.sign!=t.sign||dot(a.a,t.a)!=u||dot(b.a,t.a)!=u)continue;
                if(s.nonneg(1,c.a,sub(c.a,t.a))&&s.nonneg(1,t.a,sub(t.a,c.a)))return true;
            }
        }
    }
    return false;
}
Z nodes,cuts[5];
bool exclude(const Shape &s,const Rot &r,Goal u){
    Z target=u.a*F*F,pq[]={s.cap[0],s.cap[1]},proj[2][13][8];
    // H e1 and H^-T e3 are orthogonal with Euclidean product 1/s.
    Z z=2*u.a*s.box[4].l-3*u.b*F;
    if(z>=0&&z*z>=8*sq(u.b*F)){cuts[0]++;return true;}
    for(int i=0;i<13;i++){
        for(int d=0;d<2;d++){
            auto &v=s.v[d][i];auto &t=proj[d][i];Z best=0;
            for(int j=0;j<4;j++){
                Z m=dot(r.c[j],v.m),e=dot(r.w[j],v.w);
                t[j]=m+e;t[j^7]=-m+e;best=max(best,abs(m)+e);
            }
            pq[d]=min(pq[d],r.angular(v,ce(best,2*r.den)));
        }
        if(pq[0]*pq[1]*u.b<=target){cuts[1]++;return true;}
    }
    unsigned masks[2][13];E e[2][13];int count[2]{};
    for(int d=0;d<2;d++){
        Z P=target/(u.b*pq[1-d]);
        for(int i=0;i<13;i++){
            const Vec &v=s.v[d][i];
            Z g=3*v.n-P*P;if(g<=0){cuts[1]++;return true;}
            // Necessary center projection, by rotating back a projection >P.
            Z threshold=P-ce(P*sq(r.delta),2*F*F)-ce(r.delta*rt(g),F);
            unsigned m=255;
            for(int k=0;k<3;k++){
                Z center=dot(r.row[k],v.m),err=dot(r.wrow[k],v.w)+r.spread*v.e;
                const unsigned negative[]={170,204,240};
                if(center>err)m&=~negative[k];
                else if(center< -err)m&=negative[k];
            }
            for(unsigned l=m;l;l&=l-1){
                int j=__builtin_ctz(l);
                if(proj[d][i][j]<=threshold*2*r.den)m^=1u<<j;
            }
            masks[d][i]=m;
            if(!m){cuts[1]++;return true;}
            if(!(m&(m-1)))e[d][count[d]++]=groupentry(v.lab,__builtin_ctz(m));
        }
    }
    if(witness(s,e,count)){cuts[2]++;return true;}
    // Split on one ambiguous maximizing sign at a time. This allows
    // different witnesses on opposite sides of an orthant boundary.
    if(count[0]+count[1]>=10)for(int i=0;i<13;i++)for(int d=0;d<2;d++){
        unsigned m=masks[d][i];if(__builtin_popcount(m)!=2)continue;
        bool all=true;
        for(unsigned l=m;l;l&=l-1){
            e[d][count[d]++]=groupentry(s.v[d][i].lab,__builtin_ctz(l));
            bool ok=witness(s,e,count);--count[d];
            if(!ok){all=false;break;}
        }
        if(all){cuts[3]++;return true;}
    }
    return false;
}
bool cover(const Shape &s,const Rot &r,Goal u,int &fuel,int depth){
    if(!r.valid||!s.valid){cuts[4]++;return true;}
    if(--fuel<0)return false;
    nodes++;
    if(exclude(s,r,u))return true;
    if(!depth)return false;
    int k=0;Z w=0;
    for(int j=0;j<5;j++){
        Z a=(s.box[j].h-s.box[j].l)*(j>=3?2:1);
        if(a>w){w=a;k=j;}
    }
    if(4*r.h>=w&&r.h>=2){
        Z h=r.h/2;
        for(int i:{-1,1})for(int j:{-1,1})for(int l:{-1,1})
            if(!cover(s,Rot(r.x+i*h,r.y+j*h,r.z+l*h,h),u,fuel,depth-1))return false;
    }else{
        Z m=fl(s.box[k].l+s.box[k].h,2);
        if(m==s.box[k].l||m==s.box[k].h)return false;
        for(int i:{0,1}){
            Box b=s.box;if(i)b[k].l=m;else b[k].h=m;
            if(!cover(Shape(b),r,u,fuel,depth-1))return false;
        }
    }
    return true;
}
int main(){
    vector<Shape> shapes;
    for(int a=0;a<16;a+=4)for(int b=-16;b<16;b+=4)for(int c=0;c<16;c+=4)
    for(int r=27;r<37;r++)for(int s=24;s<32;s++){
        int t[]={a,b,c,r,s},w[]={4,4,4,1,1};Box h;
        for(int j=0;j<5;j++)h[j]={t[j]*F/32,(t[j]+w[j])*F/32};
        Shape ob(h);if(ob.valid)shapes.push_back(ob);
    }
    vector<Rot> rr;
    for(Z x=-13*F/32;x<=13*F/32;x+=F/16)
    for(Z y=-13*F/32;y<=13*F/32;y+=F/16)
    for(Z z=-13*F/32;z<=13*F/32;z+=F/16){
        Rot r(x,y,z,F/32);if(r.valid)rr.push_back(r);
    }
    assert(shapes.size()==2110&&rr.size()==2712);
    vector<pair<int,int>> todo;
    auto start=chrono::steady_clock::now();
    for(int i=0;i<int(shapes.size());i++)for(int j=0;j<int(rr.size());j++)
        if(!exclude(shapes[i],rr[j],{3,1}))todo.emplace_back(i,j);
    cout<<"Target 3, initial unresolved "<<todo.size()<<"/"<<shapes.size()*rr.size()
        <<"; cuts orthogonal/length/fixed-witness/sign-split:";
    for(int i=0;i<4;i++)cout<<" "<<cuts[i];cout<<endl;
    for(Goal u:{Goal{3,1},Goal{193,64},Goal{97,32}}){
        int seconds=u.a==3?108:u.a==193?210:249;
        auto deadline=start+chrono::seconds(seconds);
        for(int budget:{160,2048,32768,524288}){
            vector<pair<int,int>> left;int attempted=0;nodes=0;fill(cuts,cuts+5,0);
            for(auto t:todo){
                if(chrono::steady_clock::now()>=deadline){left.push_back(t);continue;}
                int fuel=budget;attempted++;
                if(!cover(shapes[t.first],rr[t.second],u,fuel,50))left.push_back(t);
            }
            cout<<u.a<<"/"<<u.b<<" budget "<<budget<<" attempted "<<attempted<<"/"<<todo.size()
                <<" nodes "<<nodes<<" witness cuts "<<cuts[2]<<"+"<<cuts[3]
                <<" remaining "<<left.size()<<endl;
            todo.swap(left);
            if(todo.empty()||chrono::steady_clock::now()>=deadline)break;
        }
        if(todo.empty()){cout<<"CERTIFIED GLOBAL PRODUCT <= "<<u.a<<"/"<<u.b<<endl;break;}
        for(size_t i=0;i<min(size_t(4),todo.size());i++){
            auto [k,j]=todo[i];cout<<"residual shape lower /32:";
            for(I z:shapes[k].box)cout<<" "<<32*z.l/F;
            cout<<"; orientation center /32: "<<32*rr[j].x/F<<" "<<32*rr[j].y/F<<" "<<32*rr[j].z/F<<endl;
        }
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
        try:
            subprocess.run([str(path/"cover")], cwd=d, check=True, timeout=274)
        except subprocess.TimeoutExpired:
            print("Time limit; only completed exclusions count.")
```
