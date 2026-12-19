```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using M=unsigned;
using G=array<M,18>;
int pc(M a){return __builtin_popcount(a);}
int ix(M a){return __builtin_ctz(a);}
M bit(int i){return 1u<<i;}
#define EACH(i,m) for(M _##i=(m);_##i;_##i&=_##i-1) for(int i=ix(_##i),once##i=1;once##i;once##i=0)
bool path(const G& H,int v,M avail,int rem){
    M a=H[v]&avail;
    if(rem==1)return a;
    EACH(w,a) if(path(H,w,avail&~(H[v]|bit(w)),rem-1))return true;
    return false;
}
bool newP6(const G& H,int z){
    M old=bit(z)-1;
    if(path(H,z,old,5))return true;
    EACH(w,H[z]){
        M a=old&~(H[w]|bit(w));
        if(path(H,z,a,4))return true;
        EACH(v,H[w]&old&~H[z])
            if(path(H,z,a&~(H[v]|bit(v)),3))return true;
    }
    return false;
}
M reach(const G& H,M a){
    M q=a&-a,seen=q;
    while(q){int v=ix(q);q&=q-1;M b=H[v]&a&~seen;q|=b;seen|=b;}
    return seen;
}
struct Key{uint64_t a,b;bool operator==(const Key& k)const{return a==k.a&&b==k.b;}};
struct Hash{size_t operator()(const Key& k)const{return (k.a^(k.b*0x9e3779b97f4a7c15ULL))*0xbf58476d1ce4e5b9ULL;}};
using Parts=array<M,18>;
Key canon(const G& H,int n,Parts P,int k){
    // Equitably refine by splitting each cell by its count into a splitter.
    for(;;){
        bool changed=false;
        for(int s=0;s<k&&!changed;s++){
            Parts Q{};int l=0;
            for(int j=0;j<k;j++){
                M a=P[j];
                if(!(a&(a-1))){Q[l++]=a;continue;}
                M by[18]={},used=0;
                EACH(i,a){int d=pc(H[i]&P[s]);by[d]|=bit(i);used|=bit(d);}
                EACH(d,used)Q[l++]=by[d];
            }
            if(l>k){P=Q;k=l;changed=true;}
        }
        if(!changed)break;
    }
    if(k==n){
        Key t{0,0};int pos=0;
        for(int i=1;i<n;i++)for(int j=0;j<i;j++,pos++)
            if(H[ix(P[i])]&P[j]){
                if(pos<64)t.a|=uint64_t(1)<<pos;else t.b|=uint64_t(1)<<(pos-64);
            }
        return t;
    }
    int j=-1;
    for(int i=0;i<k;i++)if(pc(P[i])>1&&(j<0||pc(P[i])<pc(P[j])))j=i;
    Key best{~uint64_t(0),~uint64_t(0)};M used=0;
    EACH(v,P[j]){
        bool twin=false;
        EACH(u,used)if(!((H[v]^H[u])&~(bit(v)|bit(u)))){twin=true;break;}
        if(twin)continue;
        used|=bit(v);
        Parts Q=P;
        for(int i=k;i>j+1;i--)Q[i]=P[i-1];
        Q[j]=bit(v);Q[j+1]=P[j]^bit(v);
        Key t=canon(H,n,Q,k+1);
        if(t.b<best.b||(t.b==best.b&&t.a<best.a))best=t;
    }
    return best;
}
int game(const G& H,int n,int r){
    M U=bit(r)-1,D[18],safe[18][18],E[18][18],B[18][18],T[18][18];
    for(int i=0;i<n;i++)D[i]=H[i]|bit(i);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(!(E[i][j]=safe[i][j]=U&~(D[i]|D[j])))return 1;
    for(int turn=2;;turn++){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            M b=0;EACH(v,E[i][j])b|=D[v];B[i][j]=B[j][i]=b&U;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            M b=U;EACH(v,D[i])b&=B[v][j];T[i][j]=b;
        }
        bool change=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            M b=safe[i][j];EACH(v,D[j])b&=T[i][v];
            if(!b)return turn;
            change|=(b!=E[i][j]);E[i][j]=E[j][i]=b;
        }
        if(!change)return 0;
    }
}
G attach(G H,int n,M A){
    EACH(i,A)H[i]|=bit(n);
    H[n]=A;return H;
}
void screen(const G& H,int n,int delta,map<int,long long>& out){
    for(M a=1;a<bit(n);a++){
        if(pc(a)>=delta)continue;
        bool ok=true;EACH(v,a)if(pc(H[v])>=delta){ok=false;break;}
        if(!ok)continue;
        G J=attach(H,n,a);
        if(path(J,n,bit(n)-1,4)||newP6(J,n))continue;
        ++out[game(J,n+1,n)];
    }
}
int main(int argc,char**argv){
    int d=atoi(argv[1]),limit=atoi(argv[2]);
    auto start=chrono::steady_clock::now();
    vector<G> level(1,G{});
    for(int n=1;n<=14;n++){
        printf("d=%d n=%d connected_P6free=%zu\n",d,n,level.size());fflush(stdout);
        if(n>=10){
            int hard=0;map<int,long long> t7,t8;
            for(auto& H:level){
                if(game(H,n,n))continue;
                hard++;
                if(n>=13){
                    screen(H,n,7,t7);
                    if(n==13)screen(H,n,8,t8);
                    if(hard<=12){
                        printf("hard residual adjacency masks (row i, bit j):");
                        for(int i=0;i<n;i++)printf(" %x",H[i]);puts("");
                    }
                }
            }
            printf("two-cop-resistant=%d",hard);
            if(n>=13){
                printf("; eligible (residual,type) by single-entrance capture turns (0=evasion):");
                for(auto [t,c]:t7)printf(" cap7:t%d=%lld",t,c);
                for(auto [t,c]:t8)printf(" cap8:t%d=%lld",t,c);
            }
            puts("");fflush(stdout);
        }
        if(n==14||level.empty())break;
        vector<G> next;unordered_set<Key,Hash> seen;
        size_t done=0;
        for(auto& H:level){
            if((done++&127)==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>limit){
                printf("PARTIAL d=%d parent_order=%d parents_finished=%zu/%zu unique_children=%zu\n",
                       d,n,done-1,level.size(),next.size());return 0;
            }
            M all=bit(n)-1, avail=0,noncut=0;
            int deg[18],upper=d;
            for(int i=0;i<n;i++){
                deg[i]=pc(H[i]);if(deg[i]<d)avail|=bit(i);
                M rest=all^bit(i);
                if(reach(H,rest)==rest){noncut|=bit(i);upper=min(upper,deg[i]+1);}
            }
            for(M a=avail;a;a=(a-1)&avail){
                int s=pc(a);if(s>upper)continue;
                // Delete a minimum-degree NONCUT vertex in the child. Every
                // old noncut vertex remains noncut except a sole attachment.
                bool ok=true;
                EACH(v,noncut)if(a!=bit(v)&&deg[v]+int(bool(a&bit(v)))<s){ok=false;break;}
                if(!ok)continue;
                G J=attach(H,n,a);
                if(newP6(J,n))continue;
                Parts P{};P[0]=bit(n+1)-1;
                Key k=canon(J,n+1,P,1);
                if(seen.insert(k).second)next.push_back(J);
            }
        }
        level.swap(next);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="guard22-") as tmp:
    p=Path(tmp)
    (p/"enum.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-o",str(p/"enum"),str(p/"enum.cpp")],check=True)
    import time
    until=time.monotonic()+278
    for d in (3,4,5):
        left=int(until-time.monotonic())
        if left<5:break
        try:
            subprocess.run([str(p/"enum"),str(d),str(left-3)],timeout=left,check=True)
        except subprocess.TimeoutExpired:
            print("Stopped during degree bound",d,flush=True)
            break
```
