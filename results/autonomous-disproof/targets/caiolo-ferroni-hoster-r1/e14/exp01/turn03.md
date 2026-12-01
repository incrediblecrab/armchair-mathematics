```python
from itertools import combinations_with_replacement
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
from time import monotonic
import shutil, subprocess
import numpy as np

start=monotonic()
A=(1,2,4,8,5,9,6,10,7,11,15)
V=np.array([0 if not J else 2 if J.bit_count()==1 else
            3 if J.bit_count()==2 and J!=12 else 4 for J in range(16)])
atom=np.array([[int(bool(a&J)) for J in range(16)] for a in A])
def perm(J,h):
    if h&1: J=(J&12)|((J&1)<<1)|((J&2)>>1)
    if h&2: J=(J&3)|((J&4)<<1)|((J&8)>>1)
    return J
P=[[A.index(perm(a,h)) for a in A] for h in range(4)]
def profiles(w):
    for i in range(6):
        for j in range(i,6):
            rem=10-3*w-2*(i+j)
            if rem<0: continue
            base=V+np.array([w*min(3,J.bit_count())+i*min(2,(J&14).bit_count())
                             +j*min(2,(J&13).bit_count()) for J in range(16)])
            vv=[]
            for L in combinations_with_replacement(range(11),rem):
                v=[0]*11
                for a in L: v[a]+=1
                if min(v[:4]) and len(set(v[:4]))==4: continue
                if any([v[k] for k in P[h]]<v for h in
                       ((1,2,3) if i==j else (2,))): continue
                vv.append(v)
            if vv:
                yield (base+np.array(vv)@atom).astype(np.uint8)

# For each mask J use the downset of exponents e satisfying e(T)<f(T)
# for every nonempty T contained in J. In the raw binom(n,e) basis
# all coefficients fit in this downset. In fact if I is the next
# whole-block mask, d(T\I)<f(I|(T\I))-f(I) for T\I nonempty;
# submodularity bounds that increment by f(T)-f(T&I).
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
using namespace std;
using Z=__int128_t;
struct G { Z a[7]{}; };
using Vec=vector<G>;
using Groups=array<vector<int>,15>;
unsigned char f[16], wt[16][65536];
int idx[16][65536], ch[16][16], Q[15][8], pts[5][2]={{1,1024},{1,60},{1,12},{2,7},{15,13}};
long long row[7][7]{};
Groups shapes[16][16];
vector<int> keys[16];
Vec memo[16][15];
bool ready[16][15];
Z minima[7]{};
bool have_min=false;
long long nz_total=0, baseline_count=0;
string dec(Z x){
    if(x<0) return "-"+dec(-x);
    string s;
    do { s+=char('0'+int(x%10)); x/=10; }while(x);
    reverse(s.begin(),s.end());return s;
}
void init(){
    for(int q=0;q<16;q++){
        ch[q][0]=ch[q][q]=1;
        for(int j=1;j<q;j++)ch[q][j]=ch[q-1][j-1]+ch[q-1][j];
    }
    for(int h=0;h<=14;h++)for(int j=0;2*j<=h;j++)
        Q[h][j]=(j%2?-1:1)*ch[h-j][j];
    for(int t=1;t<16;t++){
        int b=__builtin_ctz(t);
        for(int k=0;k<65536;k++)wt[t][k]=wt[t^(1<<b)][k]+((k>>(4*b))&15);
    }
    row[0][0]=row[6][6]=1;
    for(int i=1;i<=5;i++)for(int j=0;j<=6;j++){
        long long v=(i%2?-1:1);
        for(int l=0;l<6;l++)v*=l<j?-pts[i-1][0]:pts[i-1][1];
        row[i][j]=v;
    }
}
void prepare(){
    memset(ready,0,sizeof ready);
    for(int I=0;I<16;I++){
        for(int J=I;J<16;J++)if((I&~J)==0){
            auto &dst=shapes[I][J];
            for(auto &v:dst)v.clear();
            if(I==J){dst[0].push_back(0);continue;}
            int R=J^I, b=31-__builtin_clz(R), bit=1<<b, prev=R^bit;
            int lim[16];for(int t=prev;;t=(t-1)&prev){
                lim[t]=int(f[I|bit|t])-f[I];
                if(!t)break;
            }
            const auto &last=shapes[I][J^bit];
            for(int k=0;k<=13;k++)for(int code:last[k]){
                int cap=lim[0];
                for(int t=prev;t&&cap>0;t=(t-1)&prev)
                    cap=min(cap,lim[t]-wt[t][code]);
                for(int d=0;d<cap;d++)
                    dst[k+d].push_back(code|(d<<(4*b)));
            }
        }
    }
    for(int J=0;J<16;J++){
        auto &v=keys[J];v.clear();
        for(const auto &grp:shapes[0][J])v.insert(v.end(),grp.begin(),grp.end());
        // Graded order is also an increasing order for every shift e -> e-k.
        for(int i=0;i<int(v.size());i++)idx[J][v[i]]=i;
    }
}
inline void add(G &a,const G &b){
    for(int j=0;j<7;j++)a.a[j]+=b.a[j];
}
inline void addprod(G &a,const G &b,int db,int h,int scale){
    for(int j=0;j<=db;j++){
        Z v=b.a[j]*scale;
        a.a[j]+=v;
        for(int k=1;2*k<=h;k++)a.a[j+k]+=v*Q[h][k];
    }
}
const Vec& solve(int J,int q){
    Vec &v=memo[J][q];
    if(ready[J][q])return v;
    ready[J][q]=true;
    v.assign(keys[J].size(),G{});
    if(!J&&!q){v[0].a[0]=1;return v;}
    int dual=(J==15), rank=f[J]+q;
    for(int l=0;l<q;l++){
        int h=q-l, m=(h%2?1:-1)*ch[q][l];
        const Vec &src=solve(J,l);
        for(size_t e=0;e<v.size();e++)addprod(v[e],src[e],(f[J]+l)/2,h-dual,m);
    }
    for(int I=0;I<J;I++)if((I&~J)==0){
        auto &groups=shapes[I][J];
        for(int k=0;k<=13;k++)if(!groups[k].empty()){
            Vec inner(keys[I].size());
            for(int l=0;l<=q;l++){
                int h=rank-f[I]-k-l;
                assert(h>0);
                const Vec &src=solve(I,k+l);
                int m=(h%2?1:-1)*ch[q][l];
                for(size_t e=0;e<inner.size();e++)
                    addprod(inner[e],src[e],(f[I]+k+l)/2,h-dual,m);
            }
            for(int d:groups[k])for(size_t e=0;e<inner.size();e++)
                add(v[idx[J][d|keys[I][e]]],inner[e]);
        }
    }
    return v;
}
bool verify(int caseid){
    prepare();solve(15,0);
    Vec &v=memo[15][0];
    const auto &codes=keys[15];
    for(int b=0;b<4;b++){
        int sh=4*b, s=f[1<<b];
        for(size_t i=0;i<v.size();i++){
            int e=codes[i], d=(e>>sh)&15;
            for(int k=1;k<=d;k++){
                G &y=v[idx[15][e-(k<<sh)]];
                for(int j=0;j<7;j++)y.a[j]+=v[i].a[j]*ch[s][k];
            }
        }
    }
    // Raw/shift arithmetic before evaluation fits signed 128 bits:
    // replacing all signs by + bounds a coefficient by weighted chains
    // at excess sizes e, since binom(e,e)=1. There are <2^14 * 82^14
    // chains (at most 82 points including Boolean factors), and the
    // product of l1 norms of their Q-factors is <=2^14.
    for(size_t i=0;i<v.size();i++){
        const G &g=v[i];
        if(!any_of(g.a,g.a+7,[](Z z){return z!=0;}))continue;
        nz_total++;
        for(int p=0;p<7;p++){
            Z z=0;
            for(int j=0;j<7;j++){
                Z u;
                if(__builtin_mul_overflow(g.a[j],Z(row[p][j]),&u)
                   ||__builtin_add_overflow(z,u,&z)){
                    printf("sign accumulator overflow case %d p %d\n",caseid,p);
                    return false;
                }
            }
            if(!have_min || z<minima[p])minima[p]=z;
            if(z<0 || (codes[i]==0 && z==0)){
                printf("inconclusive case %d exponent %d row %d values",caseid,codes[i],p);
                for(Z a:g.a)printf(" %s",dec(a).c_str());
                puts("");return false;
            }
        }
        have_min=true;
        if(!codes[i])baseline_count++;
    }
    return true;
}
int main(int argc,char **argv){
    init();int count=0;auto t0=chrono::steady_clock::now();
    while(fread(f,1,16,stdin)==16){
        if(!verify(count)){
            printf("profile");for(int a:f)printf(" %d",a);puts("");break;
        }
        ++count;
        if((count%1000)==0 && chrono::duration<double>(chrono::steady_clock::now()-t0).count()>atoi(argv[1]))break;
    }
    printf("certified %d baseline %lld nonzero coefficient polynomials %lld\n",count,baseline_count,nz_total);
    printf("oriented numerator minima over nonzero coefficients:");
    for(Z x:minima)printf(" %s",dec(x).c_str());
    puts("");
}
'''
# Start with the portion not completed in turn 2. Each ordinal below
# is zero-based in the same w=0 order as that turn.
skip=365
parts=list(profiles(0))
fs=np.vstack(parts)
assert len(fs)==77232
print("w=0 range requested",skip,len(fs),"first",fs[skip].tolist(),flush=True)
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    with TemporaryDirectory() as td:
        path=Path(td)
        (path/"check.cpp").write_text(src)
        subprocess.run([cc,"-std=c++17","-O3","-o",str(path/"check"),str(path/"check.cpp")],check=True)
        run=subprocess.run([str(path/"check"),str(max(5,int(260-(monotonic()-start))))],
                           input=fs[skip:].tobytes(),stdout=subprocess.PIPE,check=True)
        print(run.stdout.decode(),end="")
else:
    print("C++ frontend unavailable; no additional certificates in this batch")
```
