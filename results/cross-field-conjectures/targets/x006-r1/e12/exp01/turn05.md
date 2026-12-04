```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# p[k] is the largest possible corrected deficit after also making
# an ordinary repair of size k available (whether or not it is used).
# If the ordinary deficit/repair are d,r and b=max(0,s*(1-4*owns_c)),
# then p[k]=d-(4-b)*max(r,k), for 0<=q<=M.  In particular the
# maximization is rowwise, but a surviving history is a single map.
# An ordinary item of increment z and eligible magnitude h updates
# p'[k]=z+p[max(k,h)]. This update no longer needs the c-recipient.
# For unit rows store d+b instead: when r=1 the test is d+b<=4,
# and when r=0 we have d<=0, so that same test always passes.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef __SSE2__
#include <emmintrin.h>
#endif
using namespace std;
using P=array<int16_t,16>;
using F=vector<P>;
struct Ref{F f; P low; vector<int>w; int root=-1;};
const int mag[4]={0,1,2,5};
int xcol[32][4], orderC[32];
bool le(const P&x,const P&y){
#ifdef __SSE2__
    for(int k: {0,8}) if(_mm_movemask_epi8(_mm_cmpgt_epi16(
        _mm_loadu_si128((const __m128i*)(x.data()+k)),
        _mm_loadu_si128((const __m128i*)(y.data()+k)))))return false;
    return true;
#else
    for(int i=0;i<10;i++)if(x[i]>y[i])return false;
    return true;
#endif
}
P low(const F&f){
    P z{};fill(z.begin(),z.begin()+10,30000);
    for(const auto&u:f)for(int k=0;k<10;k++)z[k]=min(z[k],u[k]);
    return z;
}
void pareto(F&f){
    sort(f.begin(),f.end()); f.erase(unique(f.begin(),f.end()),f.end());
    int n=0;
    for(int k=0;k<(int)f.size();k++){
        bool hit=false;
        for(int j=0;j<n;j++)if(le(f[j],f[k])){hit=true;break;}
        if(!hit)f[n++]=f[k];
    }
    f.resize(n);
}
bool covers(const F&f,const P&mn,const Ref&r){
    if(!le(mn,r.low))return false;
    for(const P&v:r.f){
        bool hit=false;
        for(const P&u:f)if(le(u,v)){hit=true;break;}
        if(!hit)return false;
    }
    return true;
}
P origin(){
    P p{};for(int i=0;i<2;i++)for(int k=0;k<4;k++)p[4*i+k]=-4*mag[k];
    return p;
}
F step(const F&f,int j,bool balanced=false){
    F out;out.reserve(f.size()*4);
    for(auto&u:f)for(int who=0;who<(balanced?3:4);who++){
        P v{};
        int owner=(balanced&&who==2&&xcol[j][2]>0)?3:who;
        bool ok=true;
        for(int i=0;i<2;i++){
            int x=xcol[j][i],z=x*(1-4*(owner==i));
            int h=(z>0)?(i==0?(j/4)%4:j%4):0;
            for(int k=0;k<4;k++)v[4*i+k]=u[4*i+max(k,h)]+z;
            if(v[4*i]>0){ok=false;break;}
        }
        if(!ok)continue;
        for(int i=2;i<4;i++)v[i+6]=u[i+6]+xcol[j][i]*(1-4*(i==owner));
        if(v[8]>4||v[9]>4)continue;
        if(balanced&&v[8]>v[9])swap(v[8],v[9]);
        out.push_back(v);
    }
    pareto(out);return out;
}
vector<Ref> base(){
    F f={origin()};vector<Ref> all={{f,low(f),{}}};
    for(size_t t=0;t<all.size();t++)for(int j:orderC){
        F h=step(all[t].f,j,true);P mn=low(h);bool skip=false;
        for(auto&r:all)if(covers(h,mn,r)){skip=true;break;}
        if(skip)continue;
        auto w=all[t].w;w.push_back(j);all.push_back({move(h),mn,w});
    }
    vector<Ref> out;
    for(int i=0;i<(int)all.size();i++){
        auto&r=all[i];bool skip=false;
        for(int k=0;k<(int)all.size();k++)if(k!=i&&covers(r.f,r.low,all[k])
            &&(k<i||!covers(all[k].f,all[k].low,r))){skip=true;break;}
        if(skip)continue;
        F h=r.f;
        for(auto u:r.f){swap(u[8],u[9]);h.push_back(u);}
        pareto(h);out.push_back({h,low(h),r.w});
    }
    cout<<"ordinary references raw/retained "<<all.size()<<"/"<<out.size()<<"\n";
    if(out.size()!=168)exit(2);
    return out;
}
F exceptional(const F&f,int s){
    F h;
    for(auto&u:f)for(int owner=0;owner<4;owner++){
        P v{};bool ok=true;
        for(int i=0;i<2;i++){
            int b=max(0,s*(1-4*(owner==i)));
            int d=u[4*i+3]+20,r=(d-u[4*i])/4;
            if(d-u[4*i]!=4*r||r<0||r>5)exit(3);
            for(int k=0;k<4;k++)v[4*i+k]=d-(4-b)*max(r,mag[k]);
            if(v[4*i]>0)ok=false;
        }
        for(int i=2;i<4;i++){v[6+i]=u[6+i]+max(0,s*(1-4*(owner==i)));if(v[6+i]>4)ok=false;}
        if(ok)h.push_back(v);
    }
    pareto(h);return h;
}
using Clock=chrono::steady_clock;
auto t0=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-t0).count();}
void search(const vector<Ref>&clean,const vector<Ref>&roots,const vector<int>&alpha,double deadline,int cap){
    vector<Ref> lib=clean;
    vector<int> idx;
    for(int k=0;k<(int)lib.size();k++)idx.push_back(k);
    auto resort=[&](){stable_sort(idx.begin(),idx.end(),[&](int a,int b){return lib[a].f.size()<lib[b].f.size();});};
    resort();
    auto match=[&](const F&h,const P&mn){
        for(int k:idx)if(covers(h,mn,lib[k]))return k;
        return -1;
    };
    for(auto&r:roots)if(match(r.f,r.low)<0){idx.push_back(lib.size());lib.push_back(r);}
    size_t i=clean.size();uint64_t trans=0,pure=0,exc=0,added=0;
    int maxsize=0,depth=-1,empty=0; vector<int> bw;int br=-1;
    cout<<"search alphabet "<<alpha.size()<<" retained exceptional roots "<<lib.size()-i<<"\n"<<flush;
    for(;i<lib.size();i++){
        if(sec()>deadline||(int)lib.size()>=cap)break;
        int d=lib[i].w.size();
        if(d>depth){depth=d;resort();cout<<" depth "<<d<<" pending "<<lib.size()-i<<" time "<<int(sec())<<"\n"<<flush;}
        if((i%256)==0)resort();
        for(int j:alpha){
            F h=step(lib[i].f,j);trans++;maxsize=max(maxsize,int(h.size()));
            if(h.empty()){
                ++empty;if(br<0){br=lib[i].root;bw=lib[i].w;bw.push_back(j);}
                continue;
            }
            P mn=low(h);int k=match(h,mn);
            if(k>=0){(k<(int)clean.size()?pure:exc)++;continue;}
            auto w=lib[i].w;w.push_back(j);
            idx.push_back(lib.size());lib.push_back({move(h),mn,move(w),lib[i].root});added++;
        }
    }
    cout<<"alphabet "<<alpha.size()<<" closed="<<(i==lib.size()&&empty==0)<<" processed/new-library "
        <<i-clean.size()<<"/"<<lib.size()-clean.size()<<" transitions "<<trans<<" clean/exceptional/add "
        <<pure<<"/"<<exc<<"/"<<added<<" empty "<<empty<<" max frontier "<<maxsize<<"\n";
    if(br>=0){cout<<"uniform obstruction (NOT a counterexample) root "<<br<<" V";for(int j:bw)cout<<" "<<j;cout<<"\n";}
    cout<<flush;
}
int main(){
    for(int j=0;j<32;j++){
        int s=j<16?1:-1;
        xcol[j][0]=s*mag[(j/4)%4];xcol[j][1]=s*mag[j%4];xcol[j][2]=xcol[j][3]=s;
        orderC[j]=j<16?31-j:j-16;
    }
    vector<Ref> clean=base(),roots;
    int verified=0;
    for(auto&r:clean)for(int j=0;j<32;j++){
        F h=step(r.f,j);P mn=low(h);
        if(none_of(clean.begin(),clean.end(),[&](const Ref&t){return covers(h,mn,t);}))exit(4);
        verified++;
    }
    for(int i=0;i<(int)clean.size();i++){
        F f={origin()};for(int j:clean[i].w)f=step(f,j);
        for(int s:{-1,1}){
            F h=exceptional(f,s);if(h.empty())exit(5);
            roots.push_back({h,low(h),{},2*i+(s==1)});
        }
    }
    cout<<"verified labeled ordinary transitions "<<verified<<"; uniform roots "<<roots.size()<<"\n";
    vector<int> a={21,22,25,26},b,c;
    for(int j=16;j<32;j++)b.push_back(j);
    c=b;for(int j=0;j<16;j++)c.push_back(j);
    search(clean,roots,a,30,12000);
    search(clean,roots,b,90,16000);
    search(clean,roots,c,235,35000);
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    (p/'exp.cpp').write_text(src)
    cc=shutil.which('c++') or shutil.which('g++')
    subprocess.run([cc,'-O3','-std=c++17',str(p/'exp.cpp'),'-o',str(p/'exp')],check=True)
    subprocess.run([str(p/'exp')],check=True)
```
