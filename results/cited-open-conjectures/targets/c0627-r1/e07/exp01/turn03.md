```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint32_t; using W=uint64_t;
constexpr U END=1u<<25;
int bit(U x){return __builtin_ctz(x);}
int pc(U x){return __builtin_popcount(x);}
U nextset(U x){U b=x&-x,y=x+b;return y+(((x^y)/b)>>2);}
struct Action{U tab[5][32];};
vector<Action> acts;
int G[25],A[]={0,3,5,6,7};
void init(){
    for(int i=0;i<25;i++)G[i]=A[i/5]|(A[i%5]<<3);
    array<int,5> p={0,1,2,3,4};
    do{
        array<int,5> q={0,1,2,3,4};
        do{
            for(int tr=0;tr<2;tr++){
                Action a{};
                for(int i=0;i<5;i++)for(int s=1;s<32;s++){
                    int j=bit(s),k=tr?5*q[j]+p[i]:5*p[i]+q[j];
                    a.tab[i][s]=a.tab[i][s&(s-1)]|(1u<<k);
                }
                acts.push_back(a);
            }
        }while(next_permutation(q.begin()+1,q.begin()+4));
    }while(next_permutation(p.begin()+1,p.begin()+4));
}
// Word indices are six-bit vectors; implement x -> x XOR d.
inline W perm(W x,int d){
    if(d&1)x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);
    if(d&2)x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);
    if(d&4)x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);
    if(d&8)x=((x&0x00ff00ff00ff00ffULL)<<8)|((x>>8)&0x00ff00ff00ff00ffULL);
    if(d&16)x=((x&0x0000ffff0000ffffULL)<<16)|((x>>16)&0x0000ffff0000ffffULL);
    if(d&32)x=(x<<32)|(x>>32);
    return x;
}
struct Big{W w[25][64];};
struct Small{W w[13];};
Big base,F[19];
Small f[19];
struct Part{int n,s;};
void subsets(const array<int,18>& gl,int off,array<vector<Part>,128>& bk){
    int sums[512]={},pk[9]={};
    for(int i=0;i<9;i++)for(int d=0;d<6;d++)pk[i]|=((gl[off+i]>>d)&1)<<(5*d);
    for(int m=0;m<512;m++){
        if(m)sums[m]=sums[m&(m-1)]+pk[bit(m)];
        int n=pc(m),z=n&1;
        for(int d=0;d<6;d++)z|=((sums[m]>>(5*d))&1)<<(1+d);
        bk[z].push_back({n,sums[m]});
    }
}
void initial(const array<int,18>& gl){
    base={};
    array<vector<Part>,128> left,right;
    subsets(gl,0,left);subsets(gl,9,right);
    for(int k=0;k<128;k++)for(auto a:left[k])for(auto b:right[k]){
        int s=a.s+b.s,l=0,h=0;
        for(int d=0;d<6;d++){
            int t=(4-(((s>>(5*d+1))&3)))&3;
            l|=(t&1)<<d;h|=(t>>1)<<d;
        }
        base.w[(48-a.n-b.n)/2][l]|=W(1)<<h;
    }
}
// Y=P+2V+4U, with P allowed on the support, V on Q, U on H.
// F[j] certifies residual targets for EVERY j-flag placement in the prefix.
// A present flag permits either skipping or subtracting its group column.
void qbank(const array<int,18>& gl){
    F[0]=base;
    for(int i=0;i<18;i++){
        int g=gl[i];
        for(int j=min(i+1,15);j>=max(1,9-(17-i));j--){
            bool force=(j==i+1);
            auto &a=F[j-1],&b=F[j];
            // Residual after j flags has size at least 15-j.
            for(int l=0;l<64;l++){
                int k=l^g,d=l&g;
                for(int t=max(0,15-j);t<24;t++){
                    W z=a.w[t][l]|perm(a.w[t+1][k],d);
                    b.w[t][l]=force?z:(b.w[t][l]&z);
                }
                W z=a.w[24][l];
                b.w[24][l]=force?z:(b.w[24][l]&z);
            }
            // Entries below the reachable range may come from an older support.
            if(force && 15-j>0)
                for(int t=0;t<15-j;t++)fill(b.w[t],b.w[t]+64,W(0));
        }
    }
}
bool hgame(const array<int,18>& gl,int h){
    int q=33-2*h;
    for(int t=0;t<=12;t++)f[0].w[t]=F[q].w[2*t][0];
    if(f[0].w[0]&1)return true;
    for(int i=0;i<18;i++)for(int j=min(i+1,h);j>=max(1,h-(17-i));j--){
        bool force=(j==i+1);
        for(int t=0;t<=12;t++){
            W z=f[j-1].w[t];
            if(t<12)z|=perm(f[j-1].w[t+1],gl[i]);
            f[j].w[t]=force?z:f[j].w[t]&z;
        }
    }
    return f[h].w[0]&1;
}
struct Case{U s;int orb;};
int main(){
    init();
    vector<unsigned char> seen(END);
    vector<Case> cases;
    for(U s=(1u<<18)-1;s<END;s=nextset(s)){
        if(seen[s])continue;int orb=0;
        for(auto& a:acts){
            U x=0;for(int i=0;i<5;i++)x|=a.tab[i][(s>>(5*i))&31];
            if(!seen[x]){seen[x]=1;orb++;}
        }
        cases.push_back({s,orb});
    }
    if(cases.size()!=9552)abort();
    // Distribute a deterministic partial sweep across support geometries if timed out.
    sort(cases.begin(),cases.end(),[](auto a,auto b){
        return U(a.s*2654435761u)<U(b.s*2654435761u);
    });
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    int n=0,total=0,yes[13]={},yr[13]={};U fail[13]={};
    for(auto cs:cases){
        if(sec()>235)break;
        array<int,18> gl;int k=0;
        for(U x=cs.s;x;x&=x-1)gl[k++]=G[bit(x)];
        initial(gl);qbank(gl);
        for(int h=9;h<=12;h++){
            if(hgame(gl,h)){yes[h]+=cs.orb;yr[h]++;}
            else if(!fail[h])fail[h]=cs.s;
        }
        total+=cs.orb;n++;
    }
    printf("supports swept %d/%zu reps, %d/480700 labeled, seconds %.2f\n",n,cases.size(),total,sec());
    for(int h=9;h<=12;h++)
        printf("h=%d: all flag placements even-certified on %d reps, %d labeled; not certified on %d reps; first unresolved support=%u\n",
               h,yr[h],yes[h],n-yr[h],fail[h]);
}
"""
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "game.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", str(p / "game.cpp"),
                    "-o", str(p / "game")], check=True)
    subprocess.run([str(p / "game")], check=True, timeout=260)
```
