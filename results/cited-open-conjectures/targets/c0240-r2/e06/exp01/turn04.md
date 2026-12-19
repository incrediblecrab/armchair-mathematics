```python
# Noncyclic s=1 search on every b<=7 class missed by the cyclic pass.
# Keep certificates reproducible: every search resets SplitMix64 to Bmask.
import shutil, subprocess, tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using W=uint32_t;
using L=uint64_t;
constexpr W U=0x7fffffffU;
int deg(W x){return 31-__builtin_clz(x);}
W mul(W a,W b){W c=0;while(b){if(b&1)c^=a;a<<=1;b>>=1;}return c;}
W remp(W x,W g){while(x && deg(x)>=deg(g))x^=g<<(deg(x)-deg(g));return x;}
W rot(W x){return ((x<<1)&U)|(x>>30);}
L state;
L next64(){
    L z=(state+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
int draw(int n){assert(n>0);return next64()%n;}
vector<W> gen[32];
uint8_t evenp[256][256];
void init(){
    vector<W> fac={3};
    for(W i=33;i<64;i+=2)if(!remp(U+2,i))fac.push_back(i);
    for(int m=0;m<128;m++){
        W g=1;
        for(int i=0;i<7;i++)if(m>>i&1)g=mul(g,fac[i]);
        gen[31-deg(g)].push_back(g);
    }
    for(int v=0;v<256;v++)for(int u=0;u<256;u++)
        evenp[u][v]=!__builtin_parity(unsigned(u&v));
}
bool cyclic_basis(W B,int b){
    for(W g:gen[b]){
        W piv[31]={};
        bool valid=true;
        for(int j=0;j<b && valid;j++){
            W x=(g<<j)&B;
            while(x && piv[deg(x)])x^=piv[deg(x)];
            if(x)piv[deg(x)]=x;
            else valid=false;
        }
        if(valid)return true;
    }
    return false;
}
struct Example{W B=0;int mode=0,attempt=0,step=0,nD=0,cols[31]={};};
struct Stats{
    int total=0,success[2]={},irreducible=0,maxstep=0;
    Example first,nonlinear;
    vector<W> missed;
} S[8];
void search(W B,int b){
    if(cyclic_basis(B,b))return;
    auto &s=S[b];++s.total;
    state=B;
    int k=b+1,q=1<<k;
    W Wt[31];int pos[31][7],inc[31][7],ni[31]={};
    W w=B;
    for(int t=0;t<31;t++,w=rot(w)){
        Wt[t]=w;int np=0;
        for(W z=w;z;z&=z-1){
            int j=__builtin_ctz(z);
            pos[t][np++]=j;inc[j][ni[j]++]=t;
        }
        assert(np==b);
    }
    for(int mode=0;mode<2;mode++){
        vector<int> forb;
        for(int u=1;u<q;u++){
            int y=u&15;
            bool cap=mode ? bool(u&1) : (y==1||y==2||y==4||y==8||y==15);
            if(!cap)forb.push_back(u);
        }
        for(int attempt=0;attempt<(mode?5:2);attempt++){
            int cols[31];W rows[8]={};
            for(int j=0;j<31;j++){
                cols[j]=1+draw(q-1);
                for(int i=0;i<k;i++)if(cols[j]>>i&1)rows[i]|=1U<<j;
            }
            for(int step=0;step<(mode?400:240);step++){
                W word[256]={};
                for(int u=1;u<q;u++)word[u]=word[u&(u-1)]^rows[__builtin_ctz(u)];
                int bad[31],nb=0;
                for(int t=0;t<31;t++)
                    for(int u:forb)if(!(word[u]&Wt[t])){bad[nb++]=t;break;}
                if(!nb){
                    if(find(word+1,word+q,0U)!=word+q)break;
                    // Independent check in coefficient space: enumerate every
                    // kernel and all unordered vertex pairs of the actual D.
                    bool D[256]={};int nD=0;
                    for(int t=0;t<31;t++){
                        int d=0;
                        for(int u=1;u<q;u++){
                            bool zero=true;
                            for(int p=0;p<b;p++)if(!evenp[u][cols[pos[t][p]]]){
                                zero=false;break;
                            }
                            if(zero){d++;if(!D[u]){D[u]=true;nD++;}}
                        }
                        assert(d==1);
                    }
                    for(int u=1;u<q;u++)if(D[u])
                        for(int v=1;v<u;v++)if(D[v])assert(!D[u^v]);
                    bool linear=false;
                    for(int v=1;v<q && !linear;v++){
                        linear=true;
                        for(int u=1;u<q;u++)if(D[u]&&evenp[u][v]){linear=false;break;}
                    }
                    ++s.success[mode];s.irreducible+=!linear;s.maxstep=max(s.maxstep,step);
                    Example ex;ex.B=B;ex.mode=mode;ex.attempt=attempt;ex.step=step;ex.nD=nD;
                    copy(cols,cols+31,ex.cols);
                    if(!s.first.B || B<s.first.B)s.first=ex;
                    if(!linear && (!s.nonlinear.B || B<s.nonlinear.B))s.nonlinear=ex;
                    return;
                }
                int t=bad[draw(nb)],j=pos[t][draw(b)],v;
                if(draw(12)==0)v=1+draw(q-1);
                else{
                    uint16_t score[256]={};
                    for(int l=0;l<b;l++){
                        W partial=Wt[inc[j][l]]^(1U<<j);
                        for(int u:forb)if(!(word[u]&partial))
                            for(int z=1;z<q;z++)score[z]+=evenp[u][z];
                    }
                    int best=*min_element(score+1,score+q);
                    int tie[256],nt=0;
                    for(int z=1;z<q;z++)if(score[z]==best)tie[nt++]=z;
                    v=tie[draw(nt)];
                }
                for(int z=v^cols[j];z;z&=z-1)rows[__builtin_ctz(z)]^=1U<<j;
                cols[j]=v;
            }
        }
    }
    s.missed.push_back(B);
}
int e[30],a[31],w,b;
void neck(int t,int p,int ones,int sum,W m){
    if(ones>w || ones+31-t<w)return;
    if(t==31){
        if(30%p==0 && sum%31==0)search(m|W(b-w),b);
        return;
    }
    int z=a[t-p];
    a[t]=z;neck(t+1,p,ones+z,sum+z*e[t-1],m|(W(z)<<e[t-1]));
    if(!z){a[t]=1;neck(t+1,t,ones+1,sum+e[t-1],m|(1U<<e[t-1]));}
}
int main(){
    init();int x=1;for(int &v:e){v=x;x=x*3%31;}
    int expected[]={38,2,14,2846};
    for(b=4;b<=7;b++){
        for(w=b-1;w<=b;w++)neck(1,1,0,0,0);
        auto &s=S[b];assert(s.total==expected[b-4]);
        printf("b=%d tested=%d cap_success=%d hyperplane_success=%d no_basis_subcode=%d missed=%zu max_success_step=%d\n",
               b,s.total,s.success[0],s.success[1],s.irreducible,s.missed.size(),s.maxstep);
        if(s.first.B){
            auto &ex=s.nonlinear.B?s.nonlinear:s.first;
            printf("Bmask=%u |D|=%d mode/attempt/step=%d/%d/%d cols=",
                   ex.B,ex.nD,ex.mode,ex.attempt,ex.step);
            for(int v:ex.cols)printf(" %d",v);puts("");
        }
        if(!s.missed.empty()){
            printf("First misses:");
            for(unsigned i=0;i<min(size_t(40),s.missed.size());i++)printf(" %u",s.missed[i]);
            puts("");
        }
        fflush(stdout);
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(Path(td) / "cap31")
    cc = next(p for s in ("g++", "clang++", "c++") if (p := shutil.which(s)))
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    subprocess.run([exe], check=True, timeout=282)
```
