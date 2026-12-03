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
int cut[Z][20],own[N],best[N],degree_[N],anchorDeg[N],anchorCount[N];
uint8_t rk[Z],cat[N],wt[N],remaining[N],excluded[N],credited[N];
using Bounds=array<int,180>;
using Stat=array<int,4>;
vector<int> anchors,outside,order_,records;
inline bool bad(int i,int j){
    int z=i/9,w=j/9,h=0,D=0;
    for(int k=0;k<L;k++){h+=((z>>k)&1)+((w>>k)&1)-1;D=max(D,h);}
    return D<max(i%9/3+j%9/3,i%3+j%3+rk[z]+rk[w]-L);
}
inline int cap(int z,int u,int v,int U,int V,int k){
    int d=max(u+U,v+V+rk[z]+k-L)-1;
    if(d<0||k>L-rk[z]+d)return -1;
    return cut[(M^z)|cut[z][min(d,(int)rk[z])]][k];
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
template<class F> void lattice(bool trans,F op){
    for(int r0=0;r0<L;r0++){
        int r=trans?L-1-r0:r0;
        for(int z0=0;z0<Z;z0++){
            int z=trans?z0:M-z0;
            if(rk[z]<=r)continue;
            int b=cut[z][r+1]^cut[z][r];
            if(b==(1<<(L-1))||(z&(b<<1)))continue;
            for(int t=0;t<9;t++)op(9*z+t,9*(z+b)+t);
        }
    }
}
int repair(int i){
    int o=best[i];if(o==INF||remaining[order_[o]])return o;
    int a=remaining[i]?own[i]:INF,z=i/9;
    for(int bits=z&~(z>>1)&(M>>1);bits;bits&=bits-1){
        int j=i+9*(bits&-bits);if(best[j]<a)a=min(a,repair(j));
    }
    return best[i]=a;
}
int first(const Bounds& c){
    int a=INF;
    for(int p=0;p<180;p++)if(c[p]>=0){
        int j=9*c[p]+p/20;if(best[j]<a)a=min(a,repair(j));
    }
    return a==INF?-1:order_[a];
}
void init(){
    for(int z=0;z<Z;z++){
        rk[z]=__builtin_popcount((unsigned)z);unsigned t=z;
        for(int k=0;k<20;k++){cut[z][k]=z^t;t&=t-1;}
    }
    vector<Stat> down(N);
    for(int i=0;i<N;i++){
        int z=i/9,u=i%9/3,v=i%3,w=wt[i]=(1+(u==1))*(1+(v==1));
        bool a=2-u+rk[z&255]>=6&&rk[z>>9]+v<=5;
        bool b=2-u+rk[z&1023]>=7&&rk[z>>11]+v<=4;
        cat[i]=a+2*b;
        if(bad(i,i)){assert(!a&&!b);cat[i]=4;continue;}
        down[i]={a?0:w,a?0:1,w,a?w:0};
        (a?anchors:outside).push_back(i);
    }
    lattice(false,[&](int a,int b){for(int k=0;k<4;k++)down[a][k]+=down[b][k];});
    for(int i=0;i<N;i++)if(cat[i]<4){
        Bounds c;restrictTo(c,i,true);Stat s{};
        for(int p=0;p<180;p++)if(c[p]>=0)
            for(int k=0;k<4;k++)s[k]+=down[9*c[p]+p/20][k];
        anchorDeg[i]=s[0];anchorCount[i]=s[1];degree_[i]=cat[i]==2?s[3]:s[2];
    }
    sort(anchors.begin(),anchors.end(),[](int i,int j){
        return tie(anchorDeg[i],anchorCount[i],i)<tie(anchorDeg[j],anchorCount[j],j);
    });
}
struct CoverStats{int residual,cost,ng;long long checks;};
CoverStats construct(int round){
    vector<uint8_t> priority(N);
    if(round)for(int i:outside)priority[i]=remaining[i]>0;
    fill(remaining,remaining+N,0);fill(credited,credited+N,0);
    order_.clear();
    for(int i:outside)if(!excluded[i]||cat[i]==2){remaining[i]=wt[i];order_.push_back(i);}
    sort(order_.begin(),order_.end(),[&](int i,int j){
        return make_tuple(cat[i]!=2,!priority[i],degree_[i],i)<
               make_tuple(cat[j]!=2,!priority[j],degree_[j],j);
    });
    fill(own,own+N,INF);
    for(int k=0;k<(int)order_.size();k++)own[order_[k]]=k;
    for(int i=N-1;i>=0;i--){
        int z=i/9,a=own[i];
        for(int bits=z&~(z>>1)&(M>>1);bits;bits&=bits-1)a=min(a,best[i+9*(bits&-bits)]);
        best[i]=a;
    }
    records.clear();CoverStats s{};
    for(int i:anchors){
        Bounds base;restrictTo(base,i,true);int w=wt[i];
        while(w){
            Bounds c=base;int take=w;int g[24],n=0;g[n++]=i;
            for(;;){
                int j=first(c);if(j<0)break;
                assert(n<24);g[n++]=j;take=min(take,(int)remaining[j]);restrictTo(c,j,false);
            }
            records.push_back(take);records.push_back(n);
            for(int k=0;k<n;k++){
                int j=g[k];records.push_back(j);credited[j]+=take;assert(credited[j]<=wt[j]);
                if(k)remaining[j]-=take;
                for(int t=0;t<k;t++){assert(bad(j,g[t]));++s.checks;}
            }
            w-=take;s.cost+=take;s.ng++;
        }
    }
    assert(s.cost==P);
    for(int i=0;i<N;i++)if(cat[i]<4&&!excluded[i]){
        assert(credited[i]+remaining[i]==wt[i]);s.residual+=remaining[i];
    }
    for(int i:outside)if(cat[i]==2)assert(!remaining[i]);
    return s;
}
FILE* transcript;
void logvector(const vector<int>& x){
    int n=x.size();assert(fwrite(&n,4,1,transcript)==1);
    assert(fwrite(x.data(),4,n,transcript)==x.size());
}
constexpr int probes=9;
int condition(int round,int pass){
    vector<int> lost(N),rdown(N),ticket;
    int residual=0,empty=0;long long survivingCredit=0;
    for(int i:outside)if(!excluded[i]&&remaining[i]){
        rdown[i]=remaining[i];residual+=remaining[i];ticket.push_back(i);
    }
    if(!residual)return -1;
    for(size_t h=0;h<records.size();){
        int w=records[h++],n=records[h++];Bounds c;bool first=true;
        for(int j=0;j<n;j++){
            int x=records[h+j];if(excluded[x])continue;
            restrictTo(c,x,first);first=false;survivingCredit+=w;
        }
        h+=n;
        if(first){empty+=w;continue;}
        for(int p=0;p<180;p++)if(c[p]>=0)lost[9*c[p]+p/20]+=w;
    }
    if(empty>=residual){
        printf("unconditional restricted cost %d plus residual %d <= %d\n",P-empty,residual,P);
        return -1;
    }
    lattice(true,[&](int a,int b){lost[b]+=lost[a];});
    lattice(false,[&](int a,int b){rdown[a]+=rdown[b];});
    vector<int> elim;
    int rElim=0,hit[4]={},chosen[probes],want[probes],wantLost[probes];
    for(int k=0;k<probes;k++)chosen[k]=ticket[(uint64_t)(17+k*119939)%ticket.size()];
    for(int i=0;i<N;i++)if(cat[i]<4&&!excluded[i]){
        Bounds c;restrictTo(c,i,true);int conflictResidual=0;
        for(int p=0;p<180;p++)if(c[p]>=0)conflictResidual+=rdown[9*c[p]+p/20];
        int r=residual-conflictResidual,l=empty+lost[i];
        assert(r>=0&&l>=0&&l<=P);
        if(l>=r){elim.push_back(i);hit[cat[i]]++;rElim+=remaining[i];}
        for(int k=0;k<probes;k++)if(i==chosen[k]){want[k]=r;wantLost[k]=l;}
    }
    // Independent direct checks of both sides of the conditional bound.
    for(int k=0;k<probes;k++){
        int x=chosen[k],r=0,l=0;
        for(int i:ticket)if(!bad(i,x))r+=remaining[i];
        for(size_t h=0;h<records.size();){
            int w=records[h++],n=records[h++];bool possible=false;
            for(int t=0;t<n&&!possible;t++){
                int i=records[h+t];possible=!excluded[i]&&!bad(i,x);
            }
            h+=n;if(!possible)l+=w;
        }
        assert(r==want[k]&&l==wantLost[k]);
    }
    printf("round %d pass %d: surviving credit %lld empty cost %d residual %d; excluded profiles (other/A/B/common) %d/%d/%d/%d, excluded residual weight %d\n",
           round,pass,survivingCredit,empty,residual,hit[0],hit[1],hit[2],hit[3],rElim);
    logvector(elim);
    for(int i:elim)excluded[i]=1;
    if(rElim==residual)return -1;
    return elim.size();
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    transcript=fopen("proof.bin","wb");assert(transcript);init();
    bool proved=false;
    for(int round=0;round<12&&sec()<214&&!proved;round++){
        auto s=construct(round);
        printf("cover round %d cost %d groups %d checks %lld allowed residual %d elapsed %.2fs\n",
               round,s.cost,s.ng,s.checks,s.residual,sec());
        if(!round)assert(s.residual==14317);
        logvector(records);
        if(!s.residual){proved=true;break;}
        for(int pass=0;pass<7&&sec()<220;pass++){
            int delta=condition(round,pass);
            if(delta<0){proved=true;break;}
            if(delta==0||delta<8000)break;
        }
    }
    assert(fclose(transcript)==0);
    long long survivors=0,res=0;int np=0;
    for(int i=0;i<N;i++)if(cat[i]<4&&!excluded[i]){
        survivors+=wt[i];res+=remaining[i];np++;
    }
    printf("conditional certificate closed %s; surviving profiles %d weight %lld, last allowed residual %lld; %.2fs\n",
           proved?"YES":"NO",np,survivors,res,sec());
}
'''
with tempfile.TemporaryDirectory(prefix="anchor-condition23-",dir=".") as name:
    work=Path(name).resolve()
    (work/"conditional.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-O3","-std=c++17","conditional.cpp","-o","conditional"],
                   cwd=work,check=True)
    subprocess.run([str(work/"conditional")],cwd=work,check=True,timeout=266)
    with (work/"proof.bin").open("rb") as f:
        print("SHA256 of length-prefixed cover and simultaneous-elimination vectors:",
              hashlib.file_digest(f,"sha256").hexdigest())
```
