```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path

# Meet in the middle on EXACT even-pick spectra. One 64-bit word per
# half-length stores C4^2 x C2^2. The interface between the planes is
# just two words: their half-lengths 4 and 8. Bulk tag translations have
# no effect on these words. Count all compatible signatures before
# expanding any individual matching profiles to odd-pick witnesses.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Sig {U a,b; bool operator==(const Sig&o)const{return a==o.a&&b==o.b;}};
struct Hash{size_t operator()(Sig s)const{
    U h=s.a+0x9e3779b97f4a7c15ULL+(s.b<<6)+(s.b>>2);
    h^=s.b;h^=h>>30;h*=0xbf58476d1ce4e5b9ULL;h^=h>>27;
    return h*0x94d049bb133111ebULL;
}};
using Table=unordered_map<Sig,unsigned,Hash>;
Table tab[2][55];
int x[]={0,1,0,1,2,0,0,1,0,1}, y[]={0,0,1,1,0,2,0,0,1,1};
int order[2][6]={{4,1,0,5,2,3},{6,7,8,9}};
U all[2]{},good[2]{};
struct Type{int c,a,kind,d;};
vector<Type> types;
U xy(U b,int x,int y){
    x&=3;y&=3;
    if(x){
        U m=0x1111111111111111ULL*((1<<x)-1);
        b=((b<<x)&~m)|((b>>(4-x))&m);
    }
    if(y){
        U m=0x0001000100010001ULL*((1<<(4*y))-1);
        b=((b<<(4*y))&~m)|((b>>(16-4*y))&m);
    }
    return b;
}
U sh(U v,int t){
    if(t&1)v=((v&0x0000ffff0000ffffULL)<<16)|((v&0xffff0000ffff0000ULL)>>16);
    if(t&2)v=(v<<32)|(v>>32);
    return v;
}
using Layer=array<U,13>;
void rec(int side,int j,int cap,int colors,const Layer &dp){
    int n=side?4:6;
    if(j==n){
        all[side]++;
        if((dp[4]|dp[12])&1)return;
        good[side]++;
        tab[side][cap][{dp[4],dp[8]}]++;
        return;
    }
    if((dp[4]|dp[12])&1)return;
    const int v=order[side][j];
    // Index local XOR masks by: {0}, {d}, {0,d}, all nonzero, all.
    Layer q[5][16]{};
    for(int r=1;r<=4;r++)for(int h=r;h<=12;h++){
        U z=xy(dp[h-r],(side?-1:1)*r*x[v],(side?-1:1)*r*y[v]);
        q[r][1][h]=z;
        U other=0;
        for(int d=1;d<=3;d++){
            U t=sh(z,d);other|=t;
            q[r][1<<d][h]=t;q[r][1|(1<<d)][h]=z|t;
        }
        q[r][14][h]=other;q[r][15][h]=other|z;
    }
    for(auto T:types){
        // GL(2,2) only on the lower plane. All upper orientations retained.
        if(!side && T.kind==1 && T.d>colors+1)continue;
        int ms[5]{};
        for(int r=1;r<=T.a;r++){
            if(!T.kind)ms[r]=1;
            if(T.kind==1)ms[r]=(1<<T.d)|(r<T.a);
            if(T.kind==2)ms[r]=r==T.a?14:15;
            if(T.kind==3)ms[r]=r==1?14:1;
        }
        bool kill=false;
        for(int r=1;r<=T.a;r++)
            if((q[r][ms[r]][4]|q[r][ms[r]][12])&1){kill=true;break;}
        if(kill)continue;
        Layer nd=dp;
        for(int r=1;r<=T.a;r++)
            for(int h=r;h<=12;h++)nd[h]|=q[r][ms[r]][h];
        rec(side,j+1,cap+T.c,T.kind==1?max(colors,T.d):colors,nd);
    }
}
int main(){
    // Pure 2a and 2a+1 have identical even spectra, use maximal c
    // provisionally. All other reduced shapes have fixed capacity.
    for(int a=0;a<=3;a++)types.push_back({2*a+1,a,0,0});
    for(int a=1;a<=4;a++){
        for(int d=1;d<=3;d++)types.push_back({2*a,a,1,d});
        types.push_back({2*a+1,a,2,0});
    }
    types.push_back({4,2,3,0});
    Layer dp{};dp[0]=1;
    for(int s:{1,0}){
        rec(s,0,0,0,dp);
        U sigs=0;for(auto &t:tab[s])sigs+=t.size();
        printf("plane %d internally avoiding descriptors %llu, distinct (max capacity,signature) %llu\n",
               s,(unsigned long long)good[s],(unsigned long long)sigs);fflush(stdout);
    }
    // Orthogonal-vector queries. Index the distinct upper signatures by
    // 128 transposed bitsets; sorting lower query bits by selectivity
    // makes testing whole blocks cheap.
    U pairs=0,descs=0,queries=0;
    map<int,U> bylen;
    for(int u=0;u<=36;u++){
        if(tab[1][u].empty())continue;
        vector<pair<Sig,unsigned>> up(tab[1][u].begin(),tab[1][u].end());
        int N=(up.size()+63)/64;
        vector<array<U,128>> ok(N);
        int freq[128]{},ord[128];
        for(int i=0;i<128;i++)ord[i]=i;
        for(int i=0;i<(int)up.size();i++)for(int k=0;k<128;k++){
            U v=k<64?up[i].first.b:up[i].first.a;
            if(!(v>>(k%64)&1)){
                ok[i/64][k]|=U(1)<<(i%64);freq[k]++;
            }
        }
        sort(ord,ord+128,[&](int a,int b){return freq[a]<freq[b];});
        for(int l=max(0,47-u);l<=54;l++)for(const auto &item:tab[0][l]){
            auto s=item.first;queries++;
            int lits[128],n=0;
            for(int j:ord)if((j<64?s.a:s.b)>>(j%64)&1)lits[n++]=j;
            for(int w=0;w<N;w++){
                U z=~U(0);
                if(w==N-1 && up.size()%64)z=(U(1)<<(up.size()%64))-1;
                for(int j=0;j<n && z;j++)z&=ok[w][lits[j]];
                while(z){
                    int id=64*w+__builtin_ctzll(z);z&=z-1;
                    if((s.a&up[id].first.b)||(s.b&up[id].first.a))abort();
                    U m=U(item.second)*up[id].second;
                    pairs++;descs+=m;bylen[u+l]+=m;
                }
            }
        }
    }
    printf("lower signature queries %llu; compatible signature pairs %llu; normalized even-avoiding descriptor pairs %llu\n",
           (unsigned long long)queries,(unsigned long long)pairs,(unsigned long long)descs);
    printf("by maximum total capacity:");
    for(auto &x:bylen)printf(" %d:%llu",x.first,(unsigned long long)x.second);
    puts("");
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/'planes.cpp').write_text(src)
    subprocess.run([shutil.which('c++'),'-O3','-std=c++17',
                    str(p/'planes.cpp'),'-o',str(p/'planes')],check=True)
    subprocess.run([str(p/'planes')],check=True,timeout=265)
```
