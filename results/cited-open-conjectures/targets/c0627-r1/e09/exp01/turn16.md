```python
import base64, itertools, shutil, struct, subprocess, tempfile, zlib
from pathlib import Path

# Only 616 actual-label H-orbits remain. For h=9 it suffices to cover
# |Q|=16 at the STRONGER four-decrement budget: every Q at b=35
# contains a 16-subset. Ignore all B=0 lights. An integral flow under
# 4H+2Q supplies a small sufficient subset of Q directly. If necessary
# use decrement branching on 5H plus the Q upgrades. Mark the full
# interval of supersets of each certified subset, simultaneously for
# every choice of which (at most two) H cells lack an upgrade.
enc = r"""c-nPVe`r;86hH6Y=eyV5a&Juc9w{YLHptLHGPR~_BP|kIhKh-zf;N}c)6#A3J=~j3@JD}y6cq$b{IkE5{E?tcME@#8tUv4z9YPfS^R}kUa_#jw_j7Ldy=dU^oOjOop5N!(HP<!C0ugx$upHn4RsrS#96-Vq*$$jh8n6}60svdqEE2&#nE{vuxC-WzCaVU#=TinGvyHE`3ulvXw6RfSp}if2@Cx8*(1SkxR{?IcMzI`NLc8i?7`hP2b>L@!^FH-8&Z^tYL2V5I3eaf>zL;h%8p9{x^;?|lKzG?&jpYxIHq}QgjyO9--m&~&1Eh@J>=J9;+T)~slPfU-JIgz1TkHCzVYRDzO@KC+JoP=~Q+B)<58@vI-RCow5`rB8w2U{%ulPOFe08{_tE@MBtsiQ0zf1ZFz^flJxBK=^>wN>zYdL=a`UU9Z&CW8w3bT8`C9Sm@1AW5d41{?c-NScFl~+yP>Z}vgLEqfe_;rq4`ufp&(lkzAqc$5=E@?q6zyHgTM<92))KU8%fzE>{oDf-GOsJY%0`yxA51O5qd&r*xGmZo&5k!5_k$Rn71o!P@ciOjk)VQEA9EF|n_hn_A@?JkC=f7(R=5;t$IroEFVDQTOqQ*iW?Q=z*Pw}_<n4r46h$7Ztu+M=`#yAgwJ^VKb`~b4cz%_Ftna+da-|hGL1a+0J$I#pXZicNh2<~m&QHw$6>8!=J#^F9_?-d`?-AJ&<1G=lVB8S7dcDZ|t&Bs!ki8J880=&{^eI8nFm%V5{uC&wlYMVoiYZG?<Iks3@QnaPHy|FPC^mspXuBK^og-5J&@I^QEhAoG^9{beR<4P+SZGS=rUgnxtaf1du&d>3(-n?0Mi@rf}oihCnopu=OTT(eEM`|l?UEbzYb-pU2i%GtBtmk3x2a>!OO3yL*48z?ha?au2Z-~jidvq5Mp0$0^*mou9<5RsAfPL`$c`a{=?z8s)W4p=ve!b<WdlBCApUZCjUA;X?{_aEba|!O<0YHP*Mc;Qh%sXTC`dWBbk35APHU18lI{)>3(&GBei}G4$vQ&5n06+W>?<a?|9@IN&w;u4zs>tt7%V+lz%Cz=dQjx8{UuRv{>Rl|W?JkG4oM(HX^*lCBo&&~@n=H(&*ZPuyq0PeYi{3fisbg02-S$R(ZL|KT4QoH{!}b(#F3C9W;eE1$docu_ld^A*>ElcWSa(F_+c#mC>!NQ?m-WrFSbY0kK+>5#%wKaVgnQ-M{X;^haKkmOZ7Ig5-%}?`{VCOhPEEG5k0s+TF0y86Jp9dJd;^wKH+EF#YS86;jV+`7ldb%%e;af+vc7tA-nIV4@pr>M^tHB}cbj^>mP5hf?@JR;RMU1{Hu{G5N%XBA)jDLOdL1+z%Jf^@WBJD(GzPNyInKu;_-f8^Rz2I_39GT6i}rN9-wEnc{h0aRvYBouIl;YFSzXQ#YNSDrl@fu!`K7G<0}+_=Tm"""
raw = zlib.decompress(base64.b85decode(enc))
hs = list(itertools.accumulate(struct.unpack("<616I", raw)))
assert hs[0] == 3151414 and all(h.bit_count() == 9 for h in hs)

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
using K=unsigned;using U=unsigned long long;using V=array<int,5>;using M=array<int,25>;
const K ALL=(1u<<25)-1;int pc(K x){return __builtin_popcount(x);}
K bit(K x){return x&-x;}int ix(K x){return __builtin_ctz(x);}
struct Mar{V a;array<int,32>s;};
vector<Mar> ms; U tab[5][49][10]={};
void gen(V a,int i,int left){
    if(i==5){if(!left){Mar m={a,{}};for(K s=1;s<32;s++)m.s[s]=m.s[s-bit(s)]+a[ix(s)];
        ms.push_back(m);}return;}
    for(int x=a[i];x<=left;x+=8){V z=a;z[i]=x;gen(z,i+1,left-x);}
}
int eligible(V a,int*out){
    for(int&x:a)x=min(48,x);int j=0;
    for(int w=0;w<10;w++){
        U z=tab[0][a[0]][w]&tab[1][a[1]][w]&tab[2][a[2]][w]&tab[3][a[3]][w]&tab[4][a[4]][w];
        for(;z;z&=z-1)out[j++]=w*64+__builtin_ctzll(z);
    }return j;
}
K H;int current;long long calls,leaves,boxes,visitedW,openW,completed,misses;
chrono::steady_clock::time_point start;
bool flow(const M&u,M*y){
    if((++calls&16383)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
        printf("PARTIAL: %lld of 616 H reps completed, labeled H visited=%lld open among those=%lld; "
               "resume index=%d current H=%u; boxes=%lld Hall calls=%lld\n",
               completed,visitedW,openW,current,H,boxes,calls);exit(0);
    }
    V a={},b={};for(int k=0;k<25;k++){a[k/5]+=u[k];b[k%5]+=u[k];}
    int R[595],C[595],nr=eligible(a,R);if(!nr)return false;
    int nc=eligible(b,C);if(!nc)return false;
    int sub[32][5]={};
    for(K s=1;s<31;s++)for(int j=0;j<5;j++)sub[s][j]=sub[s-bit(s)][j]+u[5*ix(s)+j];
    for(int j=0;j<nc;j++){
        auto&c=ms[C[j]].a;int lim[32]={};
        for(int s=1;s<31;s++)for(int k=0;k<5;k++)lim[s]+=min(sub[s][k],c[k]);
        for(int i=0;i<nr;i++){
            auto&r=ms[R[i]];int t=1;while(t<31&&r.s[t]<=lim[t])++t;
            if(t<31)continue;if(!y)return true;
            int g[12][12]={};
            for(int k=0;k<5;k++){g[10][k]=r.a[k];g[k+5][11]=c[k];
                for(int l=0;l<5;l++)g[k][l+5]=u[5*k+l];}
            for(int sent=0;sent<48;){
                int p[12],q[12]={10},n=1;fill(p,p+12,-1);p[10]=10;
                for(int k=0;k<n&&p[11]<0;k++)for(int l=0;l<12;l++)if(p[l]<0&&g[q[k]][l]){
                    p[l]=q[k];q[n++]=l;}
                assert(p[11]>=0);int w=48-sent;
                for(int l=11;l!=10;l=p[l])w=min(w,g[p[l]][l]);
                for(int l=11;l!=10;l=p[l]){g[p[l]][l]-=w;g[l][p[l]]+=w;}sent+=w;
            }
            int A[5]={0,3,5,6,7},count=0,sums[6]={};
            for(int k=0;k<25;k++){int x=(*y)[k]=g[5+k%5][k/5];assert(0<=x&&x<=u[k]);count+=x;
                for(int l=0;l<3;l++){sums[l]+=x*((A[k/5]>>l)&1);sums[l+3]+=x*((A[k%5]>>l)&1);}}
            assert(count==48);for(int x:sums)assert(x%8==0);return true;
        }
    }return false;
}
M caps(K q,bool lower){
    M u={};for(int k=0;k<25;k++){
        int h=(H>>k)&1,t=(q>>k)&1;u[k]=4*h+2*t+(!lower&&(h||t));
    }return u;
}
bool easy(K q,K&req){
    M y;if(!flow(caps(q,true),&y))return false;
    req=0;for(int k=0;k<25;k++)if(y[k]>4*int((H>>k)&1))req|=1u<<k;
    assert(!(req&~q));return true;
}
bool branch(M&u,K D,int left,unordered_set<K>&done){
    if(!done.insert(D).second)return true;
    M y;if(!flow(u,left?&y:nullptr))return false;
    if(left)for(int k=0;k<25;k++)if(!(D>>k&1)&&u[k]&&y[k]==u[k]){
        --u[k];bool ok=branch(u,D|(1u<<k),left-1,done);++u[k];if(!ok)return false;
    }return true;
}
bool robust(K q){M u=caps(q,false);unordered_set<K>done;return branch(u,0,4,done);}
K small(K q,bool&ok){
    K m;
    if(easy(q,m)){
        for(K t=m&~H;t;t-=bit(t))if(m&bit(t)){
            K p;if(easy(m^bit(t),p))m=p;
        }
        return m;
    }
    if(!robust(q)){ok=false;return q;}
    ++leaves;m=q;
    for(int pass=0;pass<2;pass++)for(K t=m&(pass?H:~H);t;t-=bit(t))
        if(robust(m^bit(t)))m^=bit(t);
    return m;
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);start=chrono::steady_clock::now();
    for(int t=0;t<8;t++)gen({(-t)&7,t,t,t,(-2*t)&7},0,48);
    assert(ms.size()==595);
    auto cost=[](V a){int s=0;for(int x:a)s+=(5*x-48)*(5*x-48);return s;};
    stable_sort(ms.begin(),ms.end(),[&](auto&a,auto&b){return cost(a.a)<cost(b.a);});
    for(int i=0;i<5;i++)for(unsigned j=0;j<ms.size();j++)for(int x=ms[j].a[i];x<=48;x++)
        tab[i][x][j/64]|=1ull<<(j%64);
    vector<M> perms;V a={0,1,2,3,4};
    do{V b={0,1,2,3,4};do{for(int t=0;t<2;t++){
        M p;for(int k=0;k<25;k++)p[k]=t?5*b[k%5]+a[k/5]:5*a[k/5]+b[k%5];perms.push_back(p);
    }}while(next_permutation(b.begin()+1,b.begin()+4));}while(next_permutation(a.begin()+1,a.begin()+4));
    assert(perms.size()==72);
    vector<int> zs[3];U kill[512][3]={};
    for(int s=0;s<512;s++)if(pc(s)<=2)zs[pc(s)].push_back(s);
    for(int s=0;s<512;s++)for(int p=0;p<=2;p++)for(unsigned i=0;i<zs[p].size();i++)
        if(!(s&zs[p][i]))kill[s][p]|=1ull<<i;
    while(scanf("%u",&H)==1){
        current=completed;unordered_set<K> orbit;
        for(auto&p:perms){K v=0;for(K t=H;t;t-=bit(t))v|=1u<<p[ix(t)];orbit.insert(v);}
        assert(*min_element(orbit.begin(),orbit.end())==H);
        vector<K> out(65536),in(512);K o[16],a[9];int no=0,na=0;
        for(int k=0;k<25;k++)if(H>>k&1)a[na++]=1u<<k;else o[no++]=1u<<k;
        for(int k=1;k<65536;k++)out[k]=out[k-bit(k)]|o[ix(k)];
        for(int k=1;k<512;k++)in[k]=in[k-bit(k)]|a[ix(k)];
        vector<U> remaining(65536);long long count=0;K firstQ=0;
        for(K k=0;k<65536;k++)if(pc(k)>=7&&pc(k)<=9)
            remaining[k]=kill[0][pc(k)-7];
        for(K k=0;k<65536;k++)while(remaining[k]){
            int p=pc(k)-7,j=__builtin_ctzll(remaining[k]);
            K q=out[k]|(H^in[zs[p][j]]);assert(pc(q)==16&&pc(H|q)<=18);
            bool ok=true;K m=small(q,ok);
            if(!ok){remaining[k]^=1ull<<j;++count;if(!firstQ)firstQ=q;continue;}
            K e=0,hi=0;for(int i=0;i<16;i++)if(m&o[i])e|=1u<<i;
            for(int i=0;i<9;i++)if(m&a[i])hi|=1u<<i;
            ++boxes;K rest=65535^e;
            for(K s=rest;;s=(s-1)&rest){
                K z=e|s;int g=pc(z)-7;
                if(g>=0&&g<=2)remaining[z]&=~kill[hi][g];
                if(!s)break;
            }
            assert(!(remaining[k]>>j&1));
        }
        int w=orbit.size();visitedW+=w;completed++;
        if(count){openW+=w;misses+=count*w;
            printf("Strong-core misses H=%u weight=%d Q-count=%lld firstQ=%u\n",H,w,count,firstQ);}
    }
    assert(completed==616&&visitedW==38124);
    printf("Completed %lld H reps (%lld labeled); %lld labeled H have any strong-core miss, "
           "%lld labeled (H,Q) misses. Sufficient boxes=%lld needed decrement branching=%lld Hall calls=%lld\n",
           completed,visitedW,openW,misses,boxes,leaves,calls);
}
'''
with tempfile.TemporaryDirectory(prefix="egz_lastH_") as td:
    src, exe = Path(td, "last.cpp"), Path(td, "last")
    src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], input="\n".join(map(str, hs)), text=True,
                   check=True, timeout=278)
```
