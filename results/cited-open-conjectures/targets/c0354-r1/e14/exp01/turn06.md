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
#include <climits>
#include <cstdint>
#include <cstdio>
#include <tuple>
#include <vector>
using namespace std;
constexpr int L=19,Z=1<<L,M=Z-1,N=9*Z,P=1224392,INF=INT_MAX;
int cut[Z][20],own[N],best[N];
uint8_t rankz[Z],cat[N],wt[N],rem[N],credited[N];
struct Stat {int outside, number, all, a, b, common;};
Stat down_[N],d[N];
vector<int> anchors,outs;
inline bool bad(int i,int j){
    int z=i/9,w=j/9,h=0,D=0;
    for(int k=0;k<L;k++){h+=((z>>k)&1)+((w>>k)&1)-1;D=max(D,h);}
    return D<max(i%9/3+j%9/3,i%3+j%3+rankz[z]+rankz[w]-L);
}
inline int cap(int z,int u,int v,int U,int V,int k){
    int t=max(u+U,v+V+rankz[z]+k-L)-1;
    if(t<0||k>L-rankz[z]+t)return -1;
    return cut[(M^z)|cut[z][min(t,(int)rankz[z])]][k];
}
inline int meet(int a,int b){
    int v=0;
    while(a!=b){int p=a&-a,q=b&-b;v|=max(p,q);a^=p;b^=q;}
    return v|a;
}
using Bounds=array<int,180>;
void restrictTo(Bounds& c,int i,bool init){
    int z=i/9,u=i%9/3,v=i%3;
    for(int uv=0;uv<9;uv++)for(int k=0;k<20;k++){
        int& b=c[uv*20+k];
        if(!init&&b<0)continue;
        int t=cap(z,u,v,uv/3,uv%3,k);
        b=init||t<0?t:meet(t,b);
    }
}
int repair(int i){
    int o=best[i];
    if(o==INF||rem[outs[o]])return o;
    int a=rem[i]?own[i]:INF,z=i/9;
    for(int bits=z&~(z>>1)&(M>>1);bits;bits&=bits-1){
        int j=i+9*(bits&-bits);
        if(best[j]<a)a=min(a,repair(j));
    }
    return best[i]=a;
}
int first(const Bounds& c){
    int a=INF;
    for(int p=0;p<180;p++)if(c[p]>=0){
        int j=9*c[p]+p/20;
        if(best[j]<a)a=min(a,repair(j));
    }
    return a==INF?-1:outs[a];
}
void add(Stat& x,const Stat& y){
    x.outside+=y.outside;x.number+=y.number;x.all+=y.all;
    x.a+=y.a;x.b+=y.b;x.common+=y.common;
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    for(int z=0;z<Z;z++){
        rankz[z]=__builtin_popcount((unsigned)z);unsigned t=z;
        for(int k=0;k<=L;k++){cut[z][k]=z^t;t&=t-1;}
    }
    for(int i=0;i<N;i++){
        int z=i/9,u=i%9/3,v=i%3;
        bool a=2-u+rankz[z&255]>=6&&rankz[z>>9]+v<=5;
        bool b=2-u+rankz[z&1023]>=7&&rankz[z>>11]+v<=4;
        int w=wt[i]=(1+(u==1))*(1+(v==1));
        cat[i]=a+2*b;
        if(bad(i,i)){assert(!a&&!b);cat[i]=4;continue;}
        down_[i]={a?0:w,a?0:1,w,a?w:0,b?w:0,a&&b?w:0};
        (a?anchors:outs).push_back(i);
    }
    for(int r=0;r<L;r++)for(int z=Z-1;z>=0;--z){
        if(rankz[z]<=r)continue;
        int b=cut[z][r+1]^cut[z][r];
        if(b==(1<<(L-1))||(z&(b<<1)))continue;
        for(int uv=0;uv<9;uv++)add(down_[9*z+uv],down_[9*(z+b)+uv]);
    }
    for(int i=0;i<N;i++)if(cat[i]<4){
        Bounds c;restrictTo(c,i,true);
        for(int p=0;p<180;p++)if(c[p]>=0)add(d[i],down_[9*c[p]+p/20]);
    }
    int record=INT_MAX;
    for(int mode=0;mode<12 && sec()<219;mode++){
        for(int i:outs)rem[i]=wt[i];
        fill(credited,credited+N,0);
        auto ak=[&](int i)->long long{
            const Stat& s=d[i];
            if(mode==3||mode==7)return s.outside+(long long)3*s.b;
            if(mode==4||mode==8)return s.outside-s.b;
            if(mode==5)return cat[i]==1?s.b:s.outside;
            if(mode==9)return (long long)s.outside*(cat[i]==1?2:1);
            if(mode==10)return (long long)s.outside*(cat[i]==3?2:1);
            return s.outside;
        };
        auto ok=[&](int i)->long long{
            const Stat& s=d[i];
            if(mode==1||mode==7)return s.a;
            if(mode==2||mode==8)return s.a+s.b-s.common;
            if(mode==5||mode==6)return cat[i]==2?s.a:s.all;
            if(mode==11)return (long long)s.a*3+s.all;
            return s.all;
        };
        sort(anchors.begin(),anchors.end(),[&](int i,int j){
            return make_tuple(ak(i),d[i].number,i)<make_tuple(ak(j),d[j].number,j);
        });
        sort(outs.begin(),outs.end(),[&](int i,int j){
            return make_tuple(cat[i]!=2,ok(i),i)<make_tuple(cat[j]!=2,ok(j),j);
        });
        fill(own,own+N,INF);
        for(int k=0;k<(int)outs.size();k++)own[outs[k]]=k;
        for(int i=N-1;i>=0;i--){
            int z=i/9,a=own[i];
            for(int bits=z&~(z>>1)&(M>>1);bits;bits&=bits-1)
                a=min(a,best[i+9*(bits&-bits)]);
            best[i]=a;
        }
        vector<uint32_t> cert;
        cert.reserve(6500000);
        long long checks=0,cost=0,leftB=356664,leftO=1815264;
        int ng=0;
        for(int i:anchors){
            Bounds base;restrictTo(base,i,true);
            int w=wt[i];
            while(w){
                Bounds c=base;int take=w;
                vector<int> g{i};
                for(;;){
                    int j=first(c);if(j<0)break;
                    g.push_back(j);take=min(take,(int)rem[j]);restrictTo(c,j,false);
                }
                cert.push_back(take);cert.push_back(g.size());
                for(int p=0;p<(int)g.size();p++){
                    int j=g[p];
                    cert.push_back(j);credited[j]+=take;assert(credited[j]<=wt[j]);
                    if(p){
                        assert(rem[j]>=take);rem[j]-=take;
                        (cat[j]==2?leftB:leftO)-=take;
                    }
                    for(int q=0;q<p;q++){assert(bad(j,g[q]));++checks;}
                }
                w-=take;cost+=take;++ng;
            }
        }
        int rb=0,ro=0,np=0;
        for(int i=0;i<N;i++)if(cat[i]<4){
            if(cat[i]&1)assert(credited[i]==wt[i]);
            else {assert(credited[i]+rem[i]==wt[i]);(cat[i]==2?rb:ro)+=rem[i];np+=rem[i]>0;}
        }
        assert(rb==leftB&&ro==leftO&&cost==P);
        printf("dynamic rematch mode %d: B-only residual %d other residual %d distinct residual %d; groups %d cost %lld checks %lld elapsed %.2f\n",
               mode,rb,ro,np,ng,cost,checks,sec());
        if(rb+ro<record){
            record=rb+ro;FILE* f=fopen("best.bin","wb");assert(f);
            assert(fwrite(cert.data(),4,cert.size(),f)==cert.size());assert(fclose(f)==0);
        }
        if(!record)break;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="rematch23-",dir=".") as name:
    work=Path(name).resolve()
    (work/"rematch.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-O3","-std=c++17","rematch.cpp","-o","rematch"],cwd=work,check=True)
    subprocess.run([str(work/"rematch")],cwd=work,check=True,timeout=265)
    import hashlib
    with (work/"best.bin").open("rb") as f:
        print("best cover SHA256 (uint32 LE cost,length,IDs):",hashlib.file_digest(f,"sha256").hexdigest())
```
