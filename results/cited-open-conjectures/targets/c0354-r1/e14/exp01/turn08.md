```python
import hashlib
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
int cut[Z][20],own[N],best[N],deg[N],adeg[N],anum[N],key_[N];
uint8_t rankz[Z],cat[N],wt[N],rem[N],credited[N];
uint16_t mask_[N];
using Bounds=array<int,180>;
using Stat=array<int,4>;
vector<int> anc,outs;
inline bool bad(int i,int j){
    int z=i/9,w=j/9,h=0,D=0;
    for(int k=0;k<L;k++){h+=((z>>k)&1)+((w>>k)&1)-1;D=max(D,h);}
    return D<max(i%9/3+j%9/3,i%3+j%3+rankz[z]+rankz[w]-L);
}
inline int cap(int z,int u,int v,int U,int V,int k){
    int d=max(u+U,v+V+rankz[z]+k-L)-1;
    if(d<0||k>L-rankz[z]+d)return -1;
    return cut[(M^z)|cut[z][min(d,(int)rankz[z])]][k];
}
inline int meet(int a,int b){
    int c=0;
    while(a!=b){int p=a&-a,q=b&-b;c|=max(p,q);a^=p;b^=q;}
    return c|a;
}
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
int klass(int i){return (i%9)*20+rankz[i/9];}
int shell(int m){
    for(int r=0;r<=4;r++)if(m&((1<<(4-r))|(1<<(5+r))))return r;
    return 5;
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    for(int z=0;z<Z;z++){
        rankz[z]=__builtin_popcount((unsigned)z);unsigned t=z;
        for(int k=0;k<20;k++){cut[z][k]=z^t;t&=t-1;}
    }
    vector<Stat> down(N);int noWitness=0,eligible=0;
    array<int,10> products{};array<int,1024> maskMass{},maskPrice{};
    array<int,180> clMass{},clPrice{};
    for(int i=0;i<N;i++){
        int z=i/9,u=i%9/3,v=i%3,w=wt[i]=(1+(u==1))*(1+(v==1));
        int m=0;
        for(int k=0;k<10;k++){
            int j=2*k+2;
            if(2-u+rankz[z&((1<<(j-2))-1)]>=(j+2)/2 && rankz[z>>(j-1)]+v<=(20-j)/2){
                products[k]+=w;m|=1<<k;
            }
        }
        mask_[i]=m;
        bool a=m&16,b=m&32;cat[i]=a+2*b;
        if(bad(i,i)){assert(!m);cat[i]=4;continue;}
        ++eligible;if(!m)noWitness+=w;
        down[i]={a?0:w,a?0:1,w,a?w:0};
        (a?anc:outs).push_back(i);
        if(!a&&!b){maskMass[m]+=w;clMass[klass(i)]+=w;}
    }
    printf("eligible %d; eligible weight outside all ten cut products %d; cut weights:",eligible,noWitness);
    for(int n:products)printf(" %d",n);puts("");
    for(int r=0;r<L;r++)for(int z=Z-1;z>=0;--z){
        if(rankz[z]<=r)continue;
        int b=cut[z][r+1]^cut[z][r];
        if(b==(1<<(L-1))||(z&(b<<1)))continue;
        for(int uv=0;uv<9;uv++)for(int k=0;k<4;k++)
            down[9*z+uv][k]+=down[9*(z+b)+uv][k];
    }
    for(int i=0;i<N;i++)if(cat[i]<4){
        Bounds c;restrictTo(c,i,true);Stat s{};
        for(int p=0;p<180;p++)if(c[p]>=0)
            for(int k=0;k<4;k++)s[k]+=down[9*c[p]+p/20][k];
        adeg[i]=s[0];anum[i]=s[1];deg[i]=cat[i]==2?s[3]:s[2];
    }
    vector<Stat>().swap(down);
    sort(anc.begin(),anc.end(),[](int i,int j){return tie(adeg[i],anum[i],i)<tie(adeg[j],anum[j],j);});
    int record=INT_MAX;
    for(int pass=0;pass<19 && sec()<235;pass++){
        int scale[]={0,4000000,750000,250000,0,500000,0,180000};
        int strength=pass<8?scale[pass]:0;
        for(int i:outs){
            rem[i]=wt[i];int m=mask_[i];
            key_[i]=deg[i];
            if(cat[i]==2)continue;
            int r=shell(m);
            if(pass==1)key_[i]+=strength*r;
            else if(pass==2||pass==3)key_[i]+=strength*min(2,r-1);
            else if(pass==5||pass==7){
                int bonus=0;
                for(int k=0;k<10;k++)if(m&(1<<k))
                    bonus+=strength*1LL*20000/(20000+P-products[k]);
                key_[i]-=bonus;
            }
            if(pass>=4){
                key_[i]-=maskPrice[m]+clPrice[klass(i)];
            }
        }
        sort(outs.begin(),outs.end(),[](int i,int j){
            return make_tuple(cat[i]!=2,key_[i],i)<make_tuple(cat[j]!=2,key_[j],j);
        });
        fill(own,own+N,INF);
        for(int k=0;k<(int)outs.size();k++)own[outs[k]]=k;
        for(int i=N-1;i>=0;i--){
            int z=i/9,a=own[i];
            for(int bits=z&~(z>>1)&(M>>1);bits;bits&=bits-1)
                a=min(a,best[i+9*(bits&-bits)]);
            best[i]=a;
        }
        vector<uint32_t> cert;cert.reserve(6700000);
        fill(credited,credited+N,0);
        long long checks=0,cost=0;int ng=0;
        for(int i:anc){
            Bounds base;restrictTo(base,i,true);int w=wt[i];
            while(w){
                Bounds c=base;int take=w;vector<int> g{i};
                for(;;){
                    int j=first(c);if(j<0)break;
                    g.push_back(j);take=min(take,(int)rem[j]);restrictTo(c,j,false);
                }
                cert.push_back(take);cert.push_back(g.size());
                for(int k=0;k<(int)g.size();k++){
                    int j=g[k];cert.push_back(j);
                    if(k)rem[j]-=take;
                    assert((credited[j]+=take)<=wt[j]);
                    for(int t=0;t<k;t++){assert(bad(j,g[t]));++checks;}
                }
                w-=take;cost+=take;++ng;
            }
        }
        array<int,1024> rm{};array<int,180> rc{};array<int,10> byCut{};
        int residual=0,rb=0,np=0;
        for(int i=0;i<N;i++)if(cat[i]!=4){
            if(cat[i]&1)assert(credited[i]==wt[i]);
            else {
                assert(credited[i]+rem[i]==wt[i]);
                if(!rem[i])continue;
                int w=rem[i];residual+=w;np++;if(cat[i]==2){rb+=w;continue;}
                rm[mask_[i]]+=w;rc[klass(i)]+=w;
                for(int k=0;k<10;k++)if(mask_[i]&(1<<k))byCut[k]+=w;
            }
        }
        assert(cost==P);
        printf("pass %d residual %d (%d B), %d profiles; per-cut residual (overlaps allowed):",
               pass,residual,rb,np);
        for(int n:byCut)printf(" %d",n);
        printf("; groups %d checks %lld elapsed %.1f\n",ng,checks,sec());
        if(residual<record){
            record=residual;FILE* f=fopen("best.bin","wb");assert(f);
            assert(fwrite(cert.data(),4,cert.size(),f)==cert.size());assert(fclose(f)==0);
        }
        if(!record)break;
        if(pass>=3){
            for(int m=0;m<1024;m++)if(maskMass[m]){
                int step=min(300000LL,4000000LL*rm[m]/(300+maskMass[m]));
                maskPrice[m]=min(2000000,maskPrice[m]+step);
            }
            for(int k=0;k<180;k++)if(clMass[k]){
                int step=min(180000LL,2000000LL*rc[k]/(150+clMass[k]));
                clPrice[k]=min(1200000,clPrice[k]+step);
            }
        }
    }
}
'''
with tempfile.TemporaryDirectory(prefix="cut-cover23-",dir=".") as name:
    work=Path(name).resolve()
    (work/"cut.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-O3","-std=c++17","cut.cpp","-o","cut"],cwd=work,check=True)
    subprocess.run([str(work/"cut")],cwd=work,check=True,timeout=265)
    with (work/"best.bin").open("rb") as f:
        print("best SHA256 (little-endian uint32 cost,length,IDs):",
              hashlib.file_digest(f,"sha256").hexdigest())
```
