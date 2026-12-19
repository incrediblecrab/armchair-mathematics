```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Independent audit of the global cover: no packing bound, angular bound,
# SAT solver, or floating-point optimization. Enclose each rotated projection
# directly by expanding its quaternion numerator minus its center
# approximation times the denominator, through degree two.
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
using V=array<Z,3>;
struct I{Z lo,hi;};
using Box=array<I,5>;
constexpr Z F=8192,C=131072;
Z fl(Z n,Z d){assert(d>0);return n/d-(n%d<0);}
Z ce(Z n,Z d){return -fl(-n,d);}
Z rnd(Z n,Z d){return fl(n+d/2,d);}
Z rt(Z n){Z k=sqrt(double(n));while(k*k<n)++k;while(k&&(k-1)*(k-1)>=n)--k;return k;}
Z dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V cross(V a,V b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
V neg(V a){return {-a[0],-a[1],-a[2]};}
V sub(V a,V b){return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
V av(V a){return {abs(a[0]),abs(a[1]),abs(a[2])};}
Z one(V a){return abs(a[0])+abs(a[1])+abs(a[2]);}
I add(I a,I b){return {a.lo+b.lo,a.hi+b.hi};}
I times(Z k,I a){return {min(k*a.lo,k*a.hi),max(k*a.lo,k*a.hi)};}
I mul(I a,I b){Z v[]={a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi};
    return {fl(*min_element(v,v+4),F),ce(*max_element(v,v+4),F)};}
I divi(I a,I b){assert(b.lo>0);return {fl(F*a.lo,a.lo<0?b.lo:b.hi),ce(F*a.hi,a.hi<0?b.hi:b.lo)};}

struct Label{V lab,m,w;Z l1,normcap;};
struct Shape{
    Box box; Label labels[2][13]; I gram[2][3][3];bool valid=false;
    Shape(Box B):box(B){
        auto [a,b,c,r,s]=B;
        if(r.hi*r.hi+a.hi*a.hi<F*F ||
           s.hi*s.hi*F*F<r.lo*r.lo*(F*F-c.hi*c.hi))return;
        array<I,3> basis[2][3];int idx=0;
        for(int i=0;i<2;i++)for(int j=-1;j<2;j++)for(int k=-1;k<2;k++){
            if(!i&&(j<0||(!j&&k<1)))continue;
            I x{F*i,F*i},y{F*j,F*j},z{F*k,F*k},g=add(y,times(-i,a));
            array<I,3> v[]={{add(x,add(times(j,a),times(k,b))),mul(r,add(y,times(k,c))),times(k,s)},
                            {x,divi(g,r),divi(add(z,add(times(-i,b),times(-1,mul(c,g)))),s)}};
            for(int d=0;d<2;d++){
                Label &l=labels[d][idx];l.lab={i,j,k};Z n=0;
                for(int q=0;q<3;q++){
                    I u=v[d][q];Z t=max(-u.lo,u.hi);n+=t*t;
                    l.m[q]=fl(u.hi+u.lo,2);l.w[q]=u.hi-l.m[q];
                }
                if(!d&&n<F*F)return;
                l.l1=one(l.m);l.normcap=rt(3*n);
                if(i*i+j*j+k*k==1)basis[d][i?0:j?1:2]=v[d];
            }
            idx++;
        }
        assert(idx==13);
        for(int d=0;d<2;d++){
            sort(labels[d],labels[d]+13,[](const Label &x,const Label &y){
                return x.normcap==y.normcap?x.lab<y.lab:x.normcap<y.normcap;});
            for(int i=0;i<3;i++)for(int j=i;j<3;j++){
                I z{0,0};for(int k=0;k<3;k++)z=add(z,mul(basis[d][i][k],basis[d][j][k]));
                gram[d][i][j]=gram[d][j][i]=z;
            }
        }
        valid=true;
    }
    bool nonneg(int d,V a,V b)const{
        Z l=0;for(int i=0;i<3;i++)for(int j=i;j<3;j++){
            Z c=a[i]*b[j]+(i==j?0:a[j]*b[i]);
            l+=c*(c<0?gram[d][i][j].hi:gram[d][i][j].lo);
        }return l>=0;
    }
};
struct Form{
    V k,g[3],w;Z rem;
    void init(V d,V t,Z h,Z den,Z low){
        // p(t)=(F^2-|t|^2)d+2t(t.d)+2F(d cross t); R(t)^T d=p(t)/den(t).
        // k approximates C*p(t0)/den(t0) to half a unit per coordinate.
        V b=cross(d,t);Z a=dot(d,t),mm=0;
        for(int j=0;j<3;j++){
            Z p=(2*F*F-den)*d[j]+2*t[j]*a+2*F*b[j];
            k[j]=rnd(C*p,den);mm=max(mm,abs(k[j]));
        }
        for(int l=0;l<3;l++){
            V e{};e[l]=1;V b=cross(d,e);
            for(int j=0;j<3;j++){
                Z derivative=2*((j==l?a:0)+t[j]*d[l]-t[l]*d[j]+F*b[j]);
                g[l][j]=rnd(h*(C*derivative-2*t[l]*k[j]),low);
            }
        }
        // Constant residual <= den/(2*low) <= 1. Three rounded gradient
        // coefficients cost <= 3/2. For each j, all quadratic coefficient
        // magnitudes sum to <= 9*C+3*max|k|, including off-diagonal terms.
        assert(den<=2*low);
        rem=3+ce((9*C+3*mm)*h*h,low);
        for(int j=0;j<3;j++)w[j]=abs(k[j])+abs(g[0][j])+abs(g[1][j])+abs(g[2][j])+rem;
    }
    I bound(const Label &v)const{
        Z z=dot(k,v.m);
        Z e=abs(dot(g[0],v.m))+abs(dot(g[1],v.m))+abs(dot(g[2],v.m))+rem*v.l1+dot(w,v.w);
        return {z-e,z+e};
    }
};
struct Rot{
    V t;Z h;Form form[7];bool valid=true;
    Rot(V v,Z hh):t(v),h(hh){
        V l;for(int j=0;j<3;j++)l[j]=max(Z(0),abs(t[j])-h);
        for(Z a:l)if(a*a+2*F*a>F*F)valid=false;
        if(one(l)>F)valid=false;
        if(!valid)return;
        Z den=F*F+dot(t,t),low=F*F+dot(l,l);
        for(int i=0;i<7;i++){
            V d{};if(i<4)d={i&1?-1:1,i&2?-1:1,1};else d[i-4]=1;
            form[i].init(d,t,h,den,low);
        }
    }
};
struct Entry{V a;int sign;};
Entry entry(V a,int id){return id<4?Entry{a,id}:Entry{neg(a),id^7};}
bool witness(const Shape &s,Entry e[2][13],int count[2]){
    for(int d=0;d<2;d++)for(int i=2;i<count[d];i++)for(int j=1;j<i;j++){
        auto a=e[d][i],b=e[d][j];if(a.sign!=b.sign)continue;
        V t=cross(a.a,b.a);
        for(int l=0;l<j;l++){
            auto c=e[d][l];if(a.sign!=c.sign)continue;
            Z D=dot(t,c.a);if(!D)continue;
            V r=cross(b.a,c.a),q=cross(c.a,a.a),n;bool integral=true;
            for(int k=0;k<3;k++){
                Z z=r[k]+q[k]+t[k];if(z%D){integral=false;break;}n[k]=z/abs(D);
            }
            if(integral&&s.nonneg(1-d,r,n)&&s.nonneg(1-d,q,n)&&s.nonneg(1-d,t,n))return true;
        }
    }
    for(int i=1;i<count[0];i++)for(int j=0;j<i;j++){
        auto a=e[0][i],b=e[0][j];
        if(a.sign!=b.sign||!s.nonneg(0,a.a,sub(a.a,b.a))||!s.nonneg(0,b.a,sub(b.a,a.a)))continue;
        for(int k=1;k<count[1];k++){
            auto c=e[1][k];Z u=dot(a.a,c.a);if(abs(u)!=1||dot(b.a,c.a)!=u)continue;
            for(int l=0;l<k;l++){
                auto f=e[1][l];if(f.sign!=c.sign||dot(a.a,f.a)!=u||dot(b.a,f.a)!=u)continue;
                if(s.nonneg(1,c.a,sub(c.a,f.a))&&s.nonneg(1,f.a,sub(f.a,c.a)))return true;
            }
        }
    }return false;
}
Z nodes,leaves[5];
bool exclude(const Shape &s,const Rot &r){
    Z cap[]={rt(3*F*F),ce(F*rt(3*F*F),s.box[4].lo)},U[2][13][8];
    constexpr Z target=3*F*F;
    for(int i=0;i<13;i++){
        for(int d=0;d<2;d++){
            auto &v=s.labels[d][i];auto &u=U[d][i];Z best=0;
            for(int j=0;j<4;j++){
                I a=r.form[j].bound(v);u[j]=a.hi;u[7^j]=-a.lo;best=max({best,a.hi,-a.lo});
            }
            cap[d]=min({cap[d],v.normcap,ce(best,C)});
        }
        if(cap[0]*cap[1]<=target){leaves[0]++;return true;}
    }
    Entry e[2][13];int count[2]{};unsigned masks[2][13];
    for(int d=0;d<2;d++)for(int i=0;i<13;i++){
        const auto &v=s.labels[d][i];
        unsigned m=0;for(int j=0;j<8;j++)if(U[d][i][j]*cap[1-d]>target*C)m|=1u<<j;
        if(m&(m-1))for(int j=0;j<3;j++){
            I a=r.form[4+j].bound(v);unsigned negbits[]={170,204,240};
            if(a.lo>0)m&=~negbits[j];
            if(a.hi<0)m&=negbits[j];
        }
        if(!m){leaves[0]++;return true;}
        masks[d][i]=m;if(!(m&(m-1)))e[d][count[d]++]=entry(v.lab,__builtin_ctz(m));
    }
    if(witness(s,e,count)){leaves[1]++;return true;}
    if(count[0]+count[1]>=8)for(int d=0;d<2;d++)for(int i=0;i<13;i++){
        unsigned m=masks[d][i];if(__builtin_popcount(m)!=2)continue;
        bool all=true;
        for(unsigned l=m;l;l&=l-1){
            e[d][count[d]++]=entry(s.labels[d][i].lab,__builtin_ctz(l));
            bool ok=witness(s,e,count);--count[d];
            if(!ok){all=false;break;}
        }
        if(all){leaves[2]++;return true;}
    }return false;
}
bool cover(const Shape &s,const Rot &r,int &fuel,int depth){
    if(!s.valid||!r.valid){leaves[3]++;return true;}
    if(--fuel<0)return false;
    nodes++;if(exclude(s,r))return true;
    if(!depth)return false;
    int k=0;Z w=0;
    for(int j=0;j<5;j++){
        Z a=(s.box[j].hi-s.box[j].lo)*(j>=3?2:1);
        if(a>w){w=a;k=j;}
    }
    if(4*r.h>=w&&r.h>=2){
        Z h=r.h/2;
        for(int i:{-1,1})for(int j:{-1,1})for(int l:{-1,1})
            if(!cover(s,Rot({r.t[0]+i*h,r.t[1]+j*h,r.t[2]+l*h},h),fuel,depth-1))return false;
    }else{
        Z m=fl(s.box[k].hi+s.box[k].lo,2);
        if(m<=s.box[k].lo||m>=s.box[k].hi)return false;
        for(int j:{0,1}){
            Box b=s.box;if(j)b[k].lo=m;else b[k].hi=m;
            if(!cover(Shape(b),r,fuel,depth-1))return false;
        }
    }return true;
}
int main(){
    vector<Shape> shapes;vector<Rot> rr;
    for(int a=0;a<16;a+=4)for(int b=-16;b<16;b+=4)for(int c=0;c<16;c+=4)
    for(int r=27;r<37;r++)for(int s=24;s<32;s++){
        Box h;int t[]={a,b,c,r,s},w[]={4,4,4,1,1};
        for(int j=0;j<5;j++)h[j]={t[j]*F/32,(t[j]+w[j])*F/32};
        Shape ob(h);if(ob.valid)shapes.push_back(ob);
    }
    for(int x=-13;x<=13;x+=2)for(int y=-13;y<=13;y+=2)for(int z=-13;z<=13;z+=2){
        Rot r({x*F/32,y*F/32,z*F/32},F/32);if(r.valid)rr.push_back(r);
    }
    assert(shapes.size()==2110&&rr.size()==2712);
    vector<pair<int,int>> todo;
    auto deadline=chrono::steady_clock::now()+chrono::seconds(249);
    for(int i=0;i<int(shapes.size());i++)for(int j=0;j<int(rr.size());j++)
        if(!exclude(shapes[i],rr[j]))todo.emplace_back(i,j);
    cout<<"Independent polynomial cover, roots "<<shapes.size()*rr.size()<<" initial residuals "
        <<todo.size()<<" root cuts "<<leaves[0]<<" "<<leaves[1]<<" "<<leaves[2]<<endl;
    for(int budget:{192,2048,32768,524288}){
        vector<pair<int,int>> left;nodes=0;fill(leaves,leaves+5,0);size_t attempted=0;
        for(auto t:todo){
            if(chrono::steady_clock::now()>deadline){left.push_back(t);continue;}
            int f=budget;attempted++;
            if(!cover(shapes[t.first],rr[t.second],f,48))left.push_back(t);
        }
        cout<<"budget "<<budget<<" attempted "<<attempted<<"/"<<todo.size()
            <<" nodes "<<nodes<<" length/convex/split/domain cuts ";
        for(int i=0;i<4;i++)cout<<leaves[i]<<" ";
        cout<<"remaining "<<left.size()<<endl;
        todo.swap(left);if(todo.empty()||chrono::steady_clock::now()>=deadline)break;
    }
    if(todo.empty())cout<<"AUDITED GLOBAL PRODUCT <= 3, WITHOUT PACKING OR ANGULAR BOUNDS"<<endl;
    else for(size_t i=0;i<min(size_t(6),todo.size());i++){
        auto [k,j]=todo[i];cout<<"unresolved shape lower /32:";
        for(I u:shapes[k].box)cout<<" "<<32*u.lo/F;
        cout<<" orientation center /32:";for(Z a:rr[j].t)cout<<" "<<32*a/F;cout<<endl;
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++")
if compiler is None:
    print("C++ compiler unavailable")
else:
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        (path/"audit.cc").write_text(src)
        subprocess.run([compiler, "-std=c++17", "-O3", "-ftrapv", "audit.cc", "-o", "audit"],
                       cwd=d, check=True)
        try:
            subprocess.run([str(path/"audit")], cwd=d, check=True, timeout=274)
        except subprocess.TimeoutExpired:
            print("Audit time limit; do not infer coverage from unfinished roots.")
```
