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
using Z = int64_t;
using Wide = __int128_t;
constexpr Z F=8192;
Z fl(Z n,Z d) { assert(d>0); return n/d-(n%d<0); }
Z ce(Z n,Z d) { return -fl(-n,d); }
Z sq(Z x){return x*x;}
Z root(Z x){
    assert(x>=0);
    Z n=sqrt((double)x);
    while(n*n>x)--n;
    while((n+1)*(n+1)<=x)++n;
    return n;
}
Z up_root(Z x){Z n=root(x);return n+(n*n!=x);}
struct I {Z l,h;};
I add(I x,I y){return {x.l+y.l,x.h+y.h};}
I times(Z k,I x){return {min(k*x.l,k*x.h),max(k*x.l,k*x.h)};}
I mul(I x,I y){
    Z p[]={x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h};
    return {fl(*min_element(p,p+4),F),ce(*max_element(p,p+4),F)};
}
I divide(I x,I y){
    assert(y.l>0);return {fl(F*x.l,x.l>=0?y.h:y.l),ce(F*x.h,x.h>=0?y.l:y.h)};
}
Z mag(I x){return max(-x.l,x.h);}
using Box=array<I,5>;
struct V{
    Z m[3],w[3],n2=0,eu;
    V(array<I,3> a){
        for(int i=0;i<3;i++){m[i]=a[i].l+a[i].h;w[i]=a[i].h-a[i].l;n2+=sq(mag(a[i]));}
        eu=up_root(3*n2);
    }
};
using Labels=array<vector<V>,2>;
bool shape(Box const& b,Labels &v){
    auto [a,d,c,r,s]=b;
    if(sq(r.h)+sq(a.h)<F*F || sq(s.h)*F*F<sq(r.l)*(F*F-sq(c.h)))return false;
    for(int i=0;i<=1;i++)for(int j=-1;j<=1;j++)for(int k=-1;k<=1;k++){
        if(i==0 && (j<0 || (j==0 && k<=0)))continue;
        I u={F*i,F*i},t={F*j,F*j},z={F*k,F*k};
        I g=add(t,times(-i,a));
        v[0].emplace_back(array<I,3>{add(u,add(times(j,a),times(k,d))),
                                      mul(r,add(t,times(k,c))),times(k,s)});
        if(v[0].back().n2<F*F)return false;
        v[1].emplace_back(array<I,3>{u,divide(g,r),
                                    divide(add(z,add(times(-1,mul(c,g)),times(-i,d))),s)});
    }
    for(auto &vs:v)sort(vs.begin(),vs.end(),[](auto &x,auto &y){return x.n2<y.n2;});
    return true;
}
struct Rot{
    Z x,y,z,h,den,delta,coeff[4][3];
    bool needed;
    Rot(Z x,Z y,Z z,Z h):x(x),y(y),z(z),h(h){
        Z low[]={max(Z(0),abs(x)-h),max(Z(0),abs(y)-h),max(Z(0),abs(z)-h)};
        needed=low[0]+low[1]+low[2]<=F;
        for(auto t:low)if(t*t+2*F*t>F*F)needed=false;
        den=F*F+x*x+y*y+z*z;
        Z R[][3]={{den-2*(y*y+z*z),2*(x*y-F*z),2*(x*z+F*y)},
                  {2*(x*y+F*z),den-2*(x*x+z*z),2*(y*z-F*x)},
                  {2*(x*z-F*y),2*(y*z+F*x),den-2*(x*x+y*y)}};
        for(int j=0;j<4;j++)for(int k=0;k<3;k++)
            coeff[j][k]=R[0][k]+(j&1?1:-1)*R[1][k]+(j&2?1:-1)*R[2][k];
        // For q=(1,x,y,z), distance from the cube center quaternion to
        // the line through any other quaternion is <= sqrt(3)*h/F.
        // Every rotated direction turns through an angle with chord <= delta/F.
        delta=ce(7*h,2);
    }
    Z length(V const& v)const{
        Z n=0;
        for(auto &c:coeff){
            Z p=0,w=0;for(int j=0;j<3;j++){p+=c[j]*v.m[j];w+=abs(c[j])*v.w[j];}
            n=max(n,abs(p)+w);
        }
        Z z0=ce(n,2*den),g=3*v.n2-z0*z0;
        if(g<=0 || Wide(sq(delta))*sq(z0)>Wide(F*F)*g)return v.eu;
        // |d.Rv| <= z + (delta/F)*sqrt(3||v||^2-z^2) for center
        // projection z=|d.R0v|. This RHS is increasing through z0 here.
        return min(v.eu,z0+ce(delta*up_root(g),F));
    }
};
struct Goal{Z n,d;};
bool excluded(Box const& b,Labels const& vs,Rot const& R,Goal u){
    Z p=up_root(3*F*F),q=ce(F*p,b[4].l);
    // Packing on the opposite side gives additional necessary thresholds.
    auto fail=[&](){
        if(p*q*u.d<=u.n*F*F)return true;
        Wide P=p*u.d,Q=q*u.d,N=u.n*F;
        return 108*P*P*P*F*F<=19*N*N*N*b[3].l*b[4].l ||
               108*Q*Q*Q*b[3].h*b[4].h<=19*N*N*N*F*F;
    };
    for(size_t j=0;j<vs[0].size();j++){
        p=min(p,R.length(vs[0][j]));q=min(q,R.length(vs[1][j]));
        if(fail())return true;
    }
    return false;
}
struct Task{Box b;int rot;};
Z visits=0;
bool cover(Box const& b,Labels const& vs,Rot const &R,Goal u,int depth,int &fuel){
    if(!R.needed)return true;
    if(--fuel<0)return false;
    visits++;
    if(excluded(b,vs,R,u))return true;
    if(depth==0)return false;
    Z w=0;int k=0;
    for(int j=0;j<5;j++){
        Z a=(b[j].h-b[j].l)*(j>=3?2:1);
        if(a>w){w=a;k=j;}
    }
    if(4*R.h>=w && R.h>=2){
        Z h=R.h/2;
        for(int i:{-1,1})for(int j:{-1,1})for(int k:{-1,1})
            if(!cover(b,vs,Rot(R.x+i*h,R.y+j*h,R.z+k*h,h),u,depth-1,fuel))return false;
    }else{
        Z mid=(b[k].l+b[k].h)/2;
        if(mid<=b[k].l||mid>=b[k].h)return false;
        for(int j:{0,1}){
            Box child=b;if(j)child[k].l=mid;else child[k].h=mid;
            Labels vv;if(shape(child,vv)&&!cover(child,vv,R,u,depth-1,fuel))return false;
        }
    }
    return true;
}
int main(){
    vector<Rot> rots;
    // Left cubic rotations permit choosing (1,x,y,z) with maximum scalar
    // quaternion part. Quarter-turns imply |x_i|<=sqrt(2)-1; third-turns
    // imply sum |x_i|<=1. No orientation incompatible with these is needed.
    for(Z x=-13*F/32;x<=13*F/32;x+=F/16)
    for(Z y=-13*F/32;y<=13*F/32;y+=F/16)
    for(Z z=-13*F/32;z<=13*F/32;z+=F/16){
        Rot r(x,y,z,F/32);if(r.needed)rots.push_back(r);
    }
    vector<Box> boxes;
    for(int a=0;a<16;a+=4)for(int b=-16;b<16;b+=4)for(int c=0;c<16;c+=4)
    for(int r=27;r<37;r++)for(int s=24;s<32;s++){
        Box h;int l[]={a,b,c,r,s},w[]={4,4,4,1,1};
        for(int j=0;j<5;j++)h[j]={l[j]*F/32,(l[j]+w[j])*F/32};
        Labels v;if(shape(h,v))boxes.push_back(h);
    }
    cout<<"KZ-admissible coarse shape boxes "<<boxes.size()<<" rotation cubes "<<rots.size()<<endl;
    for(Goal u:vector<Goal>{{3,1},{25,8}}){
        vector<Task> todo;int unresolved_shapes=0;
        for(auto &b:boxes){
            Labels v;shape(b,v);size_t start=todo.size();
            for(size_t j=0;j<rots.size();j++)
                if(!excluded(b,v,rots[j],u))todo.push_back({b,(int)j});
            unresolved_shapes+=todo.size()!=start;
        }
        cout<<"target "<<u.n<<"/"<<u.d<<" coarse shape/rotation pairs "
            <<boxes.size()*rots.size()<<" unresolved pairs "<<todo.size()
            <<" unresolved shapes "<<unresolved_shapes<<endl;
        if(u.n==3)continue;
        auto deadline=chrono::steady_clock::now()+chrono::seconds(125);
        for(int budget:{256,4096,65536}){
            vector<Task> remain;int unattempted=0;visits=0;
            for(auto &t:todo){
                if(chrono::steady_clock::now()>=deadline){remain.push_back(t);unattempted++;continue;}
                Labels v;shape(t.b,v);int fuel=budget;
                if(!cover(t.b,v,rots[t.rot],u,36,fuel))remain.push_back(t);
            }
            cout<<"per-pair node budget "<<budget<<" visited "<<visits
                <<" unresolved coarse pairs "<<remain.size()<<" unattempted "<<unattempted<<endl;
            todo.swap(remain);
            if(todo.empty()||unattempted)break;
        }
        if(todo.empty())cout<<"CERTIFIED GLOBAL UPPER BOUND "<<u.n<<"/"<<u.d<<endl;
        else for(size_t i=0;i<min(size_t(4),todo.size());i++){
            cout<<"unresolved shape lower corner /32:";
            for(auto j:todo[i].b)cout<<" "<<j.l*32/F;
            auto &o=rots[todo[i].rot];
            cout<<" quaternion center /32: "<<o.x*32/F<<" "<<o.y*32/F<<" "<<o.z*32/F<<endl;
        }
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++")
if compiler is None:
    print("No C++ compiler available for the integer interval kernel.")
else:
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        (path/"cover.cc").write_text(src)
        subprocess.run([compiler,"-std=c++17","-O3","cover.cc","-o","cover"],
                       cwd=d,check=True)
        try:
            subprocess.run([str(path/"cover")],cwd=d,check=True,timeout=230)
        except subprocess.TimeoutExpired:
            print("Kernel reached time limit; only completed printed levels count.")
```
