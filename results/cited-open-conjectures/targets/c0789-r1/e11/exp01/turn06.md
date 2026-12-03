```python
import os
import shutil
import struct
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
from time import monotonic

# Keep the normalized pairs, rather than only counts, for the extension pass.
work = Path(tempfile.mkdtemp(prefix="pencil7-"))
src = work / "seeds.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U = unsigned long long;
using H = unsigned __int128;
using F = array<unsigned char,16>;
int D[]={1,2,3,1,2,3,0,1,2,3,4,5,6};
int arc[13][2][7][2], loc[16][16][2], gen[4][13][4];
int digit(int p,int r){return (p>>(2*r))&3;}
int change(int p,int g){
    int q=0;
    for(int r=0;r<13;r++) q|=gen[g][r][digit(p,r)];
    return q;
}
int sh(int a,int t){return a>=14?a:7*(a/7)+(a%7+t+7)%7;}
void setup(int m){
    for(int r=0;r<13;r++) for(int h=0;h<2;h++) for(int i=0;i<7;i++){
        int a=7*(3<=r&&r<6)+i, b=7*(r>=3)+(i+D[r])%7;
        if(h) swap(a,b);
        arc[r][h][i][0]=a; arc[r][h][i][1]=b;
        loc[a][b][0]=r; loc[a][b][1]=h;
    }
    for(int g=0;g<4;g++) for(int r=0;r<13;r++){
        auto vertex=[g](int a){
            int l=a/7;
            return 7*(l^(g==2))+((g==0?3:1)*(a%7)+(g==1?l:0))%7;
        };
        int a=vertex(arc[r][0][0][0]), b=vertex(arc[r][0][0][1]);
        if(g==3) swap(a,b);
        int s=loc[a][b][0], h=loc[a][b][1];
        for(int d=0;d<4;d++){
            int e=h?((d&1)*2+d/2):d;
            if((g==2)^(g==3&&!m)) e^=3;
            gen[g][r][d]=e<<(2*s);
        }
    }
}
int low(H x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
int pop(H x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
struct Seed {F f{}; array<unsigned char,13> phase{};};
struct Row {int r,h,i,a,b; U mask; H ban;};
struct Phases {
    array<H,39> col{};
    vector<Row> rows;
    vector<Seed> ans;
    int seen[13],p;
    Seed cur;
    void rec(H av,U mis,int gaps){
        if(!mis){assert(gaps==14); ans.push_back(cur); return;}
        H best=0; int size=1000;
        for(U t=mis;t;t&=t-1){
            H z=av&col[__builtin_ctzll(t)]; int n=pop(z);
            if(n<size){best=z;size=n;if(n<=1)break;}
        }
        while(best){
            int j=low(best); best&=best-1; const auto &e=rows[j];
            int old=seen[e.r],g=gaps;
            if(digit(p,e.r)==3 && old>=0){
                int d=abs(old-e.i); d=min(d,7-d);
                if(!d||(g&(1<<d)))continue;
                g|=1<<d;
            }
            seen[e.r]=e.i; cur.phase[e.r]=e.i; cur.f[e.a]=e.b;
            rec(av&~e.ban,mis&~e.mask,g);
            seen[e.r]=old;
        }
    }
    Phases(int profile,int m,int side):p(profile^(side?((1<<26)-1):0)){
        fill(seen,seen+13,-1);
        int phase=0;
        for(int r=0;r<13;r++) for(int h=0;h<2;h++)
            if(digit(p,r)&(1<<h)) phase-=(1-2*h)*D[r];
        phase=(phase%7+7)%7;
        int from=7*side,to=7*(side^(!m))+phase;
        cur.f[14]=15;cur.f[from]=14;cur.f[15]=to;
        int s=0;
        for(int r=0;r<13;r++) for(int h=0;h<2;h++) if(digit(p,r)&(1<<h)){
            for(int i=0;i<7;i++){
                int a=arc[r][h][i][0],b=arc[r][h][i][1];
                if(a==from||b==to)continue;
                int t=13+a-(a>from),v=26+b-(b>to);
                U mask=(1ULL<<s)|(1ULL<<t)|(1ULL<<v);
                H bit=H(1)<<rows.size();
                col[s]|=bit;col[t]|=bit;col[v]|=bit;
                rows.push_back({r,h,i,a,b,mask,0});
            }
            s++;
        }
        assert(s==13);
        for(auto &e:rows) for(U z=e.mask;z;z&=z-1)e.ban|=col[__builtin_ctzll(z)];
        rec((H(1)<<rows.size())-1,(1ULL<<39)-1,0);
    }
};
void verify(const F& x,const F& y){
    F f[2]={x,y};
    for(int k=0;k<2;k++){
        unsigned heads=0;
        for(int i=0;i<16;i++){
            int j=f[k][i];heads|=1u<<j;
            assert(j!=i&&f[k][j]!=i);
        }
        assert(heads==65535);
        for(int l=k;l<2;l++) for(int t=0;t<7;t++) {
            int eq=0,rev=0;
            for(int i=0;i<16;i++){
                int a=sh(i,t),b=sh(f[l][i],t);
                eq+=f[k][a]==b;rev+=f[k][b]==a;
            }
            assert(eq==(k==l&&t==0?16:1));
            assert(rev==(k==l&&t==0?0:1));
        }
    }
}
map<int,int> classes;
unordered_set<int> used;
int labelled;
void listprof(int m,int r,int p,int n0,int n3,int layer,int flow){
    if(n0>3||n3>3||n0+13-r<3||n3+13-r<3)return;
    if(r==13){
        if(layer!=-m||flow!=m-1)return;
        labelled++;
        if(!used.insert(p).second)return;
        vector<int> q{p};
        for(size_t j=0;j<q.size();j++) for(int g=0;g<4;g++){
            int z=change(q[j],g);
            if(used.insert(z).second)q.push_back(z);
        }
        classes[*min_element(q.begin(),q.end())]=q.size();
        return;
    }
    int w=r<3?1:r<6?-1:0;
    for(int d=0;d<4;d++) listprof(m,r+1,p|(d<<(2*r)),n0+(d==0),n3+(d==3),
        layer+w*((d==3)-(d==0)),flow+(r>=6)*((d==1)-(d==2)));
}
int main(int argc,char**argv){
    assert(argc==2);ofstream out(argv[1],ios::binary);
    for(int m: {1,0}){
        setup(m);labelled=0;classes.clear();used.clear();
        listprof(m,0,0,0,0,0,0);
        assert(labelled==(m?332640:341600)&&used.size()==size_t(labelled));
        assert(classes.size()==size_t(m?2340:2140));
        long long raw=0,weighted=0,sx=0,sy=0;
        int zero=0,largest=0,bigp=0;
        map<int,array<long long,3>> hist;
        for(auto [p,w]:classes){
            Phases X(p,m,0),Y(p,m,1);
            sx+=X.ans.size();sy+=Y.ans.size();
            int single[7],n=0;
            for(int r=0;r<13;r++)if(digit(p,r)==1||digit(p,r)==2)single[n++]=r;
            assert(n==7);
            int pairs=0;
            for(const auto &x:X.ans)for(const auto &y:Y.ans){
                unsigned dif=0;
                for(int r:single){
                    int d=x.phase[r]+7-y.phase[r];d=d>=7?d-7:d;
                    if(dif&(1u<<d))break;
                    dif|=1u<<d;
                }
                if(dif!=127)continue;
                verify(x.f,y.f);pairs++;
                unsigned char hdr[6]={(unsigned char)m,(unsigned char)p,
                    (unsigned char)(p>>8),(unsigned char)(p>>16),
                    (unsigned char)(p>>24),(unsigned char)w};
                out.write((char*)hdr,6);
                out.write((const char*)x.f.data(),16);
                out.write((const char*)y.f.data(),16);
            }
            zero+=!pairs;raw+=pairs;weighted+=1LL*w*pairs;
            hist[w][0]++;hist[w][1]+=pairs;hist[w][2]+=!pairs;
            if(pairs>largest){largest=pairs;bigp=p;}
        }
        for(auto [w,a]:hist)printf("m=%d weight=%d classes=%lld pairs=%lld empty=%lld\n",
            m,w,a[0],a[1],a[2]);
        printf("m=%d directed profiles=%d X,Y phase counts on reps=%lld,%lld "
               "pairs on reps=%lld labelled normalized pairs=%lld empty reps=%d "
               "max pairs=%d at base4-code=%d\n",m,labelled,sx,sy,raw,weighted,zero,largest,bigp);
        fflush(stdout);
    }
    out.close();return !out;
}
''')
exe = work / "seeds"
data = work / "pairs.bin"
cxx = shutil.which("g++") or shutil.which("clang++")
assert cxx is not None, "native C++ compiler unavailable"
subprocess.run([cxx, "-O3", "-march=native", "-std=c++17", str(src), "-o", str(exe)], check=True)
t = monotonic()
subprocess.run([str(exe), str(data)], check=True)
from hashlib import sha256
blob = data.read_bytes()
assert len(blob) % 38 == 0
cnt = Counter()
for m,p,w,x,y in struct.iter_unpack("<BIB16s16s",blob):
    cnt[m] += 1
print("extension input:", str(data), "records:", dict(cnt), "sha256:",
      sha256(blob).hexdigest(), "enumeration seconds:", round(monotonic()-t,2), flush=True)
```
