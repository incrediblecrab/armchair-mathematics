```python
from pathlib import Path
import shutil
import subprocess
import tempfile

source = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U = uint32_t;
using Z = uint64_t;
constexpr U FULL = (1u<<24)-1;
constexpr int NG = 384;
static U lut[3][256][NG];
static unsigned char invp[NG][256];
static int pt[24], blocks[24], idx[8][8], typ[24][24], crossType[24][8];
static U adj[24];
static vector<U> tr, rep;
static vector<int> weight;
static vector<array<U,256>> dp;
int pc(U x) { return __builtin_popcount(x); }
int lo(U x) { return __builtin_ctz(x); }
U lookup(U t, U p) { return dp[t>>9][invp[t&511][p]]; }
U countPM(U l, U p) { return lookup(tr[l],p); }

void init() {
    int n=0;
    for(int a=0;a<8;++a) for(int b=a+1;b<8;++b) if(a/2!=b/2) {
        idx[a][b]=idx[b][a]=n;
        pt[n]=(1<<a)|(1<<b);
        blocks[n]=(1<<(a/2))|(1<<(b/2));
        ++n;
    }
    assert(n==24);
    for(int i=0;i<24;++i) {
        for(int p=0;p<8;++p)
            crossType[i][p]=(blocks[i]&(1<<(p/2))) ? 5 : 6;
        int hist[5]={};
        for(int j=0;j<24;++j) if(i!=j) {
            bool meet=pt[i]&pt[j];
            int t=blocks[i]==blocks[j] ? (meet?1:0) :
                       !(blocks[i]&blocks[j]) ? 2 : (meet?3:4);
            ++hist[typ[i][j]=t];
        }
        assert(hist[0]==1 && hist[1]==2 && hist[2]==4 && hist[3]==8 && hist[4]==8);
    }
    array<int,4> perm={0,1,2,3};
    int g=0;
    do {
        for(int flips=0;flips<16;++flips,++g) {
            int im[8], fm[256]={};
            U lm[24];
            for(int i=0;i<8;++i)
                im[i]=2*perm[i/2]+((i&1)^((flips>>(i/2))&1));
            for(int m=0;m<256;++m) {
                if(m) fm[m]=fm[m&(m-1)]|(1<<im[lo(m)]);
                invp[g][fm[m]]=m;
            }
            for(int i=0;i<24;++i) {
                U x=fm[pt[i]];
                lm[i]=1u<<idx[lo(x)][lo(x&(x-1))];
            }
            for(int b=0;b<3;++b) for(int m=1;m<256;++m)
                lut[b][m][g]=lut[b][m&(m-1)][g]|lm[8*b+lo(m)];
        }
    } while(next_permutation(perm.begin(),perm.end()));
    assert(g==NG);
    tr.assign(1u<<24,UINT32_MAX);
    Z total=0;
    for(U l=0;l<=FULL;++l) if(tr[l]==UINT32_MAX) {
        U id=rep.size();
        rep.push_back(l);
        int stab=0;
        for(int h=0;h<NG;++h) {
            U x=lut[0][l&255][h]|lut[1][(l>>8)&255][h]|lut[2][l>>16][h];
            tr[x]=(id<<9)|h;
            stab+=(x==l);
        }
        assert(stab && NG%stab==0);
        weight.push_back(NG/stab);
        total+=weight.back();
    }
    assert(total==(1u<<24));
    dp.resize(rep.size());
    printf("group=384 line_mask_orbits=%zu; S=(lex_line_mask<<8)|point_mask\n",rep.size());
    printf("H bits 0..4: same blocks disjoint, same blocks incident, disjoint blocks, one common block incident, one common block nonincident. G types 5,6: point is mate of endpoint, point outside both blocks.\n");
}

struct Witness { U s=0,e1=0,e2=0,c=0,cc=0; };
void test(int h) {
    constexpr int val[5]={1,2,4,8,8};
    int d=0;
    for(int t=0;t<5;++t) if(h&(1<<t)) d+=val[t];
    if(d>11) return;
    for(int i=0;i<24;++i) {
        adj[i]=0;
        for(int j=0;j<24;++j) if(i!=j && !(h&(1<<typ[i][j]))) adj[i]|=1u<<j;
        assert(pc(adj[i])==23-d);
    }
    vector<int> small[17], half[17];
    for(int n=0;n<=16;++n) for(int p=0;p<256;++p) {
        int k=pc(p);
        if(k<=n && k+n<=16 && (k+n)%2==0) small[n].push_back(p);
        if(k+n==16) half[n].push_back(p);
    }
    // Pivot on the lowest line. Each child has a strictly smaller canonical mask.
    dp[0][0]=1;
    U max14[9]={};
    for(U id=1;id<rep.size();++id) {
        U l=rep[id];
        int n=pc(l);
        if(n>16) continue;
        int v=lo(l);
        U r=l&(l-1), one=tr[r], two[23];
        int m=0;
        for(U a=r&adj[v];a;a&=a-1) two[m++]=tr[r^(a&-a)];
        for(int p:small[n]) {
            U c=0;
            for(int j=0;j<m;++j) c+=lookup(two[j],p);
            for(U a=p&~pt[v];a;a&=a-1) c+=lookup(one,p^(a&-a));
            dp[id][p]=c;
            if(n+pc(p)==14) max14[pc(p)]=max(max14[pc(p)],c);
        }
    }
    int present=(127^h), missing=present;
    Witness w[7], asymmetric;
    Z total=0,bad=0,badWithGoodComplement=0;
    for(U id=0;id<rep.size();++id) {
        U l=rep[id];
        int n=pc(l);
        if(n<8 || n>16) continue;
        U opp=tr[FULL^l];
        for(U p:half[n]) {
            U c=dp[id][p], cc=lookup(opp,255^p);
            total+=weight[id];
            if(!c) {
                bad+=weight[id];
                if(cc) {
                    badWithGoodComplement+=weight[id];
                    if(!asymmetric.s) asymmetric={(l<<8)|p,0,0,0,cc};
                }
                continue;
            }
            if(!cc || !missing) continue;
            int k=16-n;
            // P(S-u-v) cannot exceed the maximum for its 14-set point count.
            int want=missing&((c<=max14[k]?31:0) |
                              (k && c<=max14[k-1]?96:0));
            if(!want) continue;
            // Every forced edge is in this one reconstructed perfect matching.
            U a=l,b=p;
            while(a && want) {
                if(!b && !(want&31)) break;
                int v=lo(a), t=-1, endpoint=-1;
                U vb=1u<<v, r=a^vb, z=0;
                for(U f=b&~pt[v];f;f&=f-1) {
                    U bit=f&-f;
                    if(countPM(r,b^bit)) {
                        endpoint=lo(bit); t=crossType[v][endpoint];
                        if(want&(1<<t)) z=countPM(l^vb,p^bit);
                        b^=bit; a=r;
                        break;
                    }
                }
                if(t<0) for(U f=r&adj[v];f;f&=f-1) {
                    U bit=f&-f;
                    if(countPM(r^bit,b)) {
                        t=typ[v][lo(bit)]; endpoint=8+lo(bit);
                        if(want&(1<<t)) z=countPM(l^vb^bit,p);
                        a=r^bit;
                        break;
                    }
                }
                assert(t>=0);
                if((want&(1<<t)) && z==c) {
                    w[t]={(l<<8)|p,U(8+v),U(endpoint),c,cc};
                    missing^=1<<t; want^=1<<t;
                }
            }
        }
    }
    assert(total==601080390 && bad>=badWithGoodComplement);
    printf("H=%02x dLL=%d bad=%llu bad_with_good_complement=%llu present=%02x forced=%02x",
           h,d,(unsigned long long)bad,(unsigned long long)badWithGoodComplement,present,present^missing);
    if(asymmetric.s) printf(" bad_S=%08x complement_PM=%u",asymmetric.s,asymmetric.cc);
    puts("");
    for(int t=0;t<7;++t) if(w[t].s)
        printf("  t=%d S=%08x e=(%u,%u) PM(S)=PM(S-endpoints)=%u PM(Sc)=%u\n",
               t,w[t].s,w[t].e1,w[t].e2,w[t].c,w[t].cc);
    if(!badWithGoodComplement && !missing) puts("  COUNTEREXAMPLE");
    fflush(stdout);
}
int main() { init(); for(int h=0;h<32;++h) test(h); }
"""
compiler = next((p for name in ("c++", "g++", "clang++") if (p := shutil.which(name))), None)
if compiler is None:
    print("No local C++ compiler; use NumPy orbit DP next.")
else:
    with tempfile.TemporaryDirectory(dir=".") as tmp:
        path = Path(tmp).resolve()
        src, exe = path / "orbit.cpp", path / "orbit"
        src.write_text(source)
        subprocess.run([compiler, "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
        with subprocess.Popen([str(exe)], stdout=subprocess.PIPE, text=True) as proc:
            for line in proc.stdout:
                print(line, end="", flush=True)
            assert proc.wait() == 0
```
