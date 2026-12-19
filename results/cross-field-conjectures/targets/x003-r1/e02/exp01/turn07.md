```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

# Exact joint subdivision of KZ shape and ambient orientation. In addition
# to individual length intervals, propagate the possible maximizing signs
# of the short primal and dual labels against one another.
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
constexpr Z F=8192;
constexpr int K=5;
Z fl(Z x,Z y){assert(y>0);return x/y-(x%y<0);}
Z ce(Z x,Z y){return -fl(-x,y);}
Z sq(Z x){return x*x;}
Z rt(Z x){assert(x>=0);Z n=sqrt((double)x);
    while(W(n)*n<x)++n;
    while(n&&W(n-1)*(n-1)>=x)--n;
    return n;}
struct I{Z l,h;};
I add(I a,I b){return {a.l+b.l,a.h+b.h};}
I sc(Z n,I a){return {min(n*a.l,n*a.h),max(n*a.l,n*a.h)};}
I mul(I a,I b){Z v[]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};
    return {fl(*min_element(v,v+4),F),ce(*max_element(v,v+4),F)};}
I divi(I a,I b){return {fl(F*a.l,a.l<0?b.l:b.h),ce(F*a.h,a.h<0?b.h:b.l)};}
using Box=array<I,5>;
using Row=array<Z,3>;
Z dot(Row a,Row b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
struct V{
    Row lab,m,w;Z n=0,e;
    V()=default;
    V(Row label,array<I,3> a):lab(label){
        for(int j=0;j<3;j++){m[j]=a[j].l+a[j].h;w[j]=a[j].h-a[j].l;
            n+=sq(max(-a[j].l,a[j].h));}
        e=rt(3*n);
    }
};
struct Goal{Z a,b;};
struct S{
    Box box;
    V v[2][13];
    unsigned char bad[K][K]{};
    bool valid=false;
    S(Box B,Goal goal):box(B){
        auto [a,b,c,r,s]=B;
        if(sq(r.h)+sq(a.h)<F*F||sq(s.h)*F*F<sq(r.l)*(F*F-sq(c.h)))return;
        int n=0;
        for(int i=0;i<2;i++)for(int j=-1;j<2;j++)for(int k=-1;k<2;k++){
            if(!i&&(j<0||(!j&&k<=0)))continue;
            Row m={i,j,k};
            I x={F*i,F*i},y={F*j,F*j},z={F*k,F*k};
            I g=add(y,sc(-i,a));
            v[0][n]=V(m,{add(x,add(sc(j,a),sc(k,b))),mul(r,add(y,sc(k,c))),sc(k,s)});
            if(v[0][n].n<F*F)return;
            v[1][n]=V(m,{x,divi(g,r),divi(add(z,add(sc(-i,b),sc(-1,mul(c,g)))),s)});
            ++n;
        }
        assert(n==13);
        for(auto &side:v)sort(side,side+13,[](const V& x,const V& y){return x.n<y.n;});
        for(int i=0;i<K;i++)for(int j=0;j<K;j++){
            const V &p=v[0][i],&q=v[1][j];
            Z k=F*F*dot(p.lab,q.lab);
            Z g=p.n*q.n;
            assert(g>=k*k && W(8)*(g-k*k)<INT64_MAX);
            Z root=3*rt(g),area=rt(8*(g-k*k));
            for(int h=0;h<4;h++){
                Z bound=root+(3-2*h)*k+((h==0||h==3)?0:area);
                if(bound*goal.b<=2*goal.a*F*F)bad[i][j]|=1<<h;
            }
            if(bad[i][j]==15)return;
        }
        valid=true;
    }
};
int support[16][8];
struct Rot{
    Z x,y,z,h,den,delta;Row c[4],w[4];bool valid=true;
    Rot(Z X,Z Y,Z Z0,Z H):x(X),y(Y),z(Z0),h(H){
        Z low[]={max(Z(0),abs(x)-h),max(Z(0),abs(y)-h),max(Z(0),abs(z)-h)};
        for(Z t:low)if(t*t+2*F*t>F*F)valid=false;
        if(low[0]+low[1]+low[2]>F)valid=false;
        den=F*F+x*x+y*y+z*z;
        Z R[][3]={{den-2*(y*y+z*z),2*(x*y-F*z),2*(x*z+F*y)},
                  {2*(x*y+F*z),den-2*(x*x+z*z),2*(y*z-F*x)},
                  {2*(x*z-F*y),2*(y*z+F*x),den-2*(x*x+y*y)}};
        for(int j=0;j<4;j++)for(int k=0;k<3;k++){
            // sign bit 1 = negative. For j<4 the third sign is positive.
            c[j][k]=(j&1?-1:1)*R[0][k]+(j&2?-1:1)*R[1][k]+R[2][k];
            w[j][k]=abs(c[j][k]);
        }
        delta=ce(7*h,2);
    }
    Z angular(Z t,const V &v)const{
        // |rotation angle| has chord <= delta/F. Negative t is handled
        // by a plain chord bound, not by an acute-angle projection bound.
        if(t<0)return t+ce(delta*v.e,F);
        Z g=3*v.n-sq(t);
        if(g<=0||W(sq(delta))*sq(t)>W(F*F)*g)return v.e;
        return min(v.e,t+ce(delta*rt(g),F));
    }
    Z eval(const V &v,Z *out)const{
        Z best=0;
        for(int j=0;j<4;j++){
            Z m=dot(c[j],v.m),e=dot(w[j],v.w);
            if(out){
                out[j]=angular(ce(m+e,2*den),v);
                out[j^7]=angular(ce(-m+e,2*den),v);
                best=max({best,out[j],out[j^7]});
            }else best=max(best,abs(m)+e);
        }
        return out?best:angular(ce(best,2*den),v);
    }
};
Z arc_pruned=0,nodes=0;
bool exclude(const S &s,const Rot &r,Goal u){
    Z p=rt(3*F*F),q=ce(F*p,s.box[4].l);
    const Z target=u.a*F*F;
    auto stop=[&](){
        if(p*q*u.b<=target)return true;
        W a=p*u.b,b=q*u.b,n=u.a*F;
        return 108*a*a*a*F*F<=19*n*n*n*s.box[3].l*s.box[4].l ||
               108*b*b*b*s.box[3].h*s.box[4].h<=19*n*n*n*F*F;
    };
    Z vals[2][K][8];
    // Use cheaper unsigned projections before computing sign domains.
    for(int i=0;i<13;i++){
        p=min(p,r.eval(s.v[0][i],nullptr));
        q=min(q,r.eval(s.v[1][i],nullptr));
        if(stop())return true;
    }
    unsigned masks[2][K]{};
    for(int i=0;i<K;i++)for(int side=0;side<2;side++){
        r.eval(s.v[side][i],vals[side][i]);
        Z mult=(side?p:q)*u.b;
        for(int c=0;c<8;c++)if(vals[side][i][c]*mult>target)masks[side][i]|=1u<<c;
        if(!masks[side][i])return true;
    }
    bool changed;
    do{
        changed=false;
        for(int i=0;i<K;i++)for(int j=0;j<K;j++){
            unsigned a=masks[0][i],b=masks[1][j],aa=0,bb=0;
            for(unsigned bits=a;bits;bits&=bits-1){
                int c=__builtin_ctz(bits);
                unsigned allowed=b&support[s.bad[i][j]][c];
                for(unsigned t=allowed;t;t&=t-1){
                    int d=__builtin_ctz(t);
                    if(vals[0][i][c]*vals[1][j][d]*u.b>target){
                        aa|=1u<<c;bb|=1u<<d;
                    }
                }
            }
            if(!aa){++arc_pruned;return true;}
            changed|=aa!=a||bb!=b;masks[0][i]=aa;masks[1][j]=bb;
        }
    }while(changed);
    return false;
}
bool cover(const S&s,const Rot&r,Goal u,int &fuel,int depth){
    if(!r.valid)return true;
    if(--fuel<0)return false;
    ++nodes;
    if(exclude(s,r,u))return true;
    if(depth==0)return false;
    Z width=0;int k=0;
    for(int j=0;j<5;j++){
        Z a=(s.box[j].h-s.box[j].l)*(j>=3?2:1);
        if(a>width){width=a;k=j;}
    }
    if(4*r.h>=width&&r.h>=2){
        Z h=r.h/2;
        for(int i:{-1,1})for(int j:{-1,1})for(int l:{-1,1})
            if(!cover(s,Rot(r.x+i*h,r.y+j*h,r.z+l*h,h),u,fuel,depth-1))return false;
    }else{
        Z mid=fl(s.box[k].l+s.box[k].h,2);
        if(mid<=s.box[k].l||mid>=s.box[k].h)return false;
        for(int j:{0,1}){
            Box b=s.box;if(j)b[k].l=mid;else b[k].h=mid;
            S child(b,u);if(child.valid&&!cover(child,r,u,fuel,depth-1))return false;
        }
    }
    return true;
}
int main(){
    for(int m=0;m<16;m++)for(int i=0;i<8;i++)for(int j=0;j<8;j++)
        if(!(m&(1<<__builtin_popcount(i^j))))support[m][i]|=1<<j;
    vector<Rot> rr;
    for(Z x=-13*F/32;x<=13*F/32;x+=F/16)
    for(Z y=-13*F/32;y<=13*F/32;y+=F/16)
    for(Z z=-13*F/32;z<=13*F/32;z+=F/16){
        Rot r(x,y,z,F/32);if(r.valid)rr.push_back(r);
    }
    auto end=chrono::steady_clock::now()+chrono::seconds(242);
    for(Goal u:vector<Goal>{{31,10},{49,16},{61,20}}){
        vector<S> shapes;
        for(int a=0;a<16;a+=4)for(int b=-16;b<16;b+=4)for(int c=0;c<16;c+=4)
        for(int r=27;r<37;r++)for(int s=24;s<32;s++){
            int t[]={a,b,c,r,s},w[]={4,4,4,1,1};Box h;
            for(int j=0;j<5;j++)h[j]={t[j]*F/32,(t[j]+w[j])*F/32};
            S obj(h,u);if(obj.valid)shapes.push_back(obj);
        }
        vector<pair<int,int>> todo;
        arc_pruned=0;
        for(size_t i=0;i<shapes.size();i++)for(size_t j=0;j<rr.size();j++)
            if(!exclude(shapes[i],rr[j],u))todo.emplace_back(i,j);
        cout<<u.a<<"/"<<u.b<<" shape-only survivors "<<shapes.size()
            <<" quaternion cubes "<<rr.size()<<" initial unresolved pairs "<<todo.size()
            <<" arc cuts "<<arc_pruned<<endl;
        for(int budget:{192,2048,32768,524288}){
            vector<pair<int,int>> left;
            nodes=arc_pruned=0;int attempted=0;
            for(auto t:todo){
                if(chrono::steady_clock::now()>=end){left.push_back(t);continue;}
                ++attempted;int fuel=budget;
                if(!cover(shapes[t.first],rr[t.second],u,fuel,40))left.push_back(t);
            }
            cout<<" budget "<<budget<<" attempted "<<attempted<<"/"<<todo.size()
                <<" nodes "<<nodes<<" arc cuts "<<arc_pruned<<" remaining coarse pairs "<<left.size()<<endl;
            todo.swap(left);
            if(todo.empty()||chrono::steady_clock::now()>=end)break;
        }
        if(!todo.empty()){
            for(size_t i=0;i<min(size_t(4),todo.size());i++){
                auto t=todo[i];auto &r=rr[t.second];
                cout<<" unresolved shape lower /32:";
                for(I v:shapes[t.first].box)cout<<" "<<32*v.l/F;
                cout<<"; orientation center /32: "<<32*r.x/F<<" "<<32*r.y/F<<" "<<32*r.z/F<<endl;
            }
            break;
        }
        cout<<"CERTIFIED GLOBAL PRODUCT <= "<<u.a<<"/"<<u.b<<endl;
        if(chrono::steady_clock::now()>=end)break;
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++")
if compiler is None:
    print("C++ compiler unavailable")
else:
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        (path/"search.cc").write_text(src)
        subprocess.run([compiler,"-std=c++17","-O3","search.cc","-o","search"],
                       cwd=d,check=True)
        try:
            subprocess.run([str(path/"search")],cwd=d,check=True,timeout=267)
        except subprocess.TimeoutExpired:
            print("Time limit; only fully covered targets are bounds.")
```
