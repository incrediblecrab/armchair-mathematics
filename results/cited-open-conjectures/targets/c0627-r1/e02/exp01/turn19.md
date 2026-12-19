```python
import base64
import itertools
import math
import shutil
import subprocess
import tempfile
import zlib
from pathlib import Path

# q=16. Put B=floor(M/4), b=sum(B), and U=supp(B). The completed
# modulus-four calculation settles b>=36. If at most s cells are occupied,
# at most floor((3s-(186-4b))/2) cells of U can have remainder <2.
# For all other cells we can use two extra copies independently of B.
# Enumerate repair signatures guaranteed after that many cell deletions.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
using namespace std;
using U=unsigned;
using T=unsigned long long;
using Clock=chrono::steady_clock;
const U F=(1u<<25)-1;
int wt(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
int g[25];U coords[6];
int add(int a,int b){return a^b^((a>>6)&(b>>6));}
int neg(int a){return a^(a>>6);}
U dep(U x,U m){
#if defined(__BMI2__)
    return _pdep_u32(x,m);
#else
    U a=0;for(;x;x>>=1,m&=m-1)if(x&1)a|=m&-m;return a;
#endif
}
vector<unsigned short> ns;
struct Rep{U e;int w;};
vector<Rep> reps[26];
Clock::time_point deadline;
struct Stop{};
void check(){if(Clock::now()>deadline)throw Stop{};}
void setup(){
    int A[5]={0,6,5,3,7};
    for(int i=0;i<25;i++){
        g[i]=A[i/5]+8*A[i%5];
        for(int k=0;k<6;k++)if(g[i]>>k&1)coords[k]|=1u<<i;
    }
    ns.resize(1u<<25);
    for(U m=1;m<=F;m++)ns[m]=add(ns[m&(m-1)],neg(g[ix(m)]<<6));
    using Perm=array<array<U,32>,5>;
    vector<Perm> perms;
    array<int,3>a={1,2,3};
    do{array<int,3>b={1,2,3};
        do{array<int,5>r={0,a[0],a[1],a[2],4},c={0,b[0],b[1],b[2],4};
            for(int t=0;t<2;t++){
                Perm z{};
                for(int i=0;i<5;i++)for(int m=1;m<32;m++){
                    int j=ix(m);
                    z[i][m]=z[i][m&(m-1)]|(1u<<(t?5*c[j]+r[i]:5*r[i]+c[j]));
                }
                perms.push_back(z);
            }
        }while(next_permutation(b.begin(),b.end()));
    }while(next_permutation(a.begin(),a.end()));
    vector<unsigned char> seen(1u<<25);
    for(U hole=0;hole<=F;hole++){
        if(seen[hole] || wt(hole)>14)continue;
        int w=0;
        for(auto &z:perms){
            U v=z[0][hole&31]|z[1][hole>>5&31]|z[2][hole>>10&31]|
                z[3][hole>>15&31]|z[4][hole>>20&31];
            if(!seen[v]){seen[v]=1;++w;}
        }
        reps[25-wt(hole)].push_back({F^hole,w});
    }
}
T xo(T a,int k){
    const T low[]={0x5555555555555555ULL,0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
        0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    for(U t=k;t;t&=t-1){int i=ix(t),d=1<<i;
        a=((a&low[i])<<d)|((a>>d)&low[i]);}
    return a;
}
struct Tab{T a[25][64]{};};
bool has(const Tab& t,int n,int z){
    return n>=0 && n<=24 && ((t.a[n][z>>6]>>(z&63))&1);
}
void append(Tab& t,int i,int top){
    int v=g[i];
    for(int j=top;j;j--)for(int p=0;p<64;p++){
        T x=t.a[j-1][p];
        if(x && t.a[j][p^v]!=~T(0))t.a[j][p^v]|=xo(x,p&v);
    }
}
// Return true iff some <=k deletions hit every witness mask.
bool transversal(const vector<U>& words,U deleted,int k){
    U first=0;
    for(U w:words)if(!(w&deleted)){first=w;break;}
    if(!first)return true;
    if(k==0)return false;
    if(k==1){
        U meet=first;
        for(U w:words)if(!(w&deleted) && !(meet&=w))return false;
        return true;
    }
    for(U p=first;p;p&=p-1)
        if(transversal(words,deleted|(p&-p),k-1))return true;
    return false;
}
vector<U> words[13*4096];
vector<int> keys;
int seed(Tab& t,U E,int holes,int b){
    for(int k:keys)words[k].clear();keys.clear();
    int piv[7]={};U repr[7]={},basis[25];int dim=0;
    for(U m=E;m;m&=m-1){
        int i=ix(m),v=g[i]|64;U w=1u<<i;
        while(v){
            int j=31-__builtin_clz(v);
            if(!piv[j]){piv[j]=v;repr[j]=w;break;}
            v^=piv[j];w^=repr[j];
        }
        if(!v)basis[dim++]=w;
    }
    U w=0;
    for(int j=1;j<(1<<dim);j++){
        w^=basis[ix(j)];int r=0;
        for(int i=0;i<6;i++){
            int y=wt(w&coords[i]);
            r|=((y>>1)&1)<<(6+i);r|=((y>>2)&1)<<i;
        }
        int k=(wt(w)/2)*4096+r;
        if(words[k].empty())keys.push_back(k);
        words[k].push_back(w);
    }
    // Turn 17-18: b=35 needs only the empty repair and six terms
    // of ordinary coordinate sum four in each coordinate.
    int special=3*4096+63;
    if(b==35 && !words[special].empty() && !transversal(words[special],0,holes))
        return -1;
    t.a[0][0]=1;int top=0;
    for(int k:keys)if(!transversal(words[k],0,holes)){
        int j=k>>12,z=k&4095;t.a[j][z>>6]|=T(1)<<(z&63);top=max(top,j);
    }
    return top;
}
void close_up(vector<T>& bits,int s){
    const T lo[]={0x5555555555555555ULL,0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
        0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    for(auto &v:bits)for(int j=0;j<6;j++)v|=(v&lo[j])<<(1<<j);
    for(int i=6;i<s;i++){
        int b=1<<(i-6);
        for(int j=0;j<(int)bits.size();j+=2*b)
            for(int k=0;k<b;k++)bits[j+b+k]|=bits[j+k];
    }
}
long long reuse,mixed;
U badK,badJ;
U find_doubles(const Tab& t,U K,U J){
    for(U z=J;z;z=(z-1)&J){
        U free=K^z;int n=24-2*wt(z),v=ns[z]>>6;
        for(U y=free;;y=(y-1)&free){
            if(has(t,n-wt(y),ns[y]^v))return z;
            if(!y)break;
        }
    }
    return 0;
}
bool covers(U E,int s,int b,int holes){
    Tab t;int top=seed(t,E,holes,b);
    if(top<0){++reuse;return true;}
    for(U p=E;p;p&=p-1){top=min(24,top+1);append(t,ix(p),top);}
    if(has(t,24,0))return true;
    int d=b-s;U N=1u<<s;
    vector<T> single(N>>6),dbl(N>>6);
    U m=0;
    for(U block=0;block<N/64;block++){
        T x=0,y=0;
        for(int j=0;j<64;j++,m=(m-E)&E){
            int z=ns[m],n=wt(m);
            x|=T(has(t,24-n,z))<<j;
            y|=T(has(t,24-2*n,z>>6))<<j;
        }
        single[block]=x;dbl[block]=y;
    }
    close_up(single,s);close_up(dbl,s);
    for(U block=0;block<N/64;block++)for(T live=~single[block];live;live&=live-1){
        U k=64*block+__builtin_ctzll(live);int n=wt(k),j=d-n;
        if(j<0 || j>n)continue;
        U K=dep(k,E),limit=1u<<n,comb=(1u<<j)-1;
        vector<U> certs;
        while(comb<limit){
            U z=dep(comb,k);
            if(!(dbl[z>>6]>>(z&63)&1)){
                U J=dep(z,E);
                bool hit=false;
                for(U a:certs)if(!(a&~J)){hit=true;break;}
                if(!hit){
                    if((++mixed&65535)==0)check();
                    U a=find_doubles(t,K,J);
                    if(!a){badK=K;badJ=J;return false;}
                    certs.push_back(a);
                }
            }
            if(!comb)break;
            U lo=comb&-comb,r=comb+lo;comb=r|(((comb^r)>>2)/lo);
        }
    }
    return true;
}
long long choose(int n,int k){
    long long t=1;for(int i=1;i<=k;i++)t=t*(n-i+1)/i;return t;
}
int main(){
    deadline=Clock::now()+chrono::seconds(259);
    setup();
    int printed=0;
    for(int s=14;s<=25;s++){
        int minb=(186-3*s+3)/4;long long misses=0;
        for(int b=minb;b<36;b++){
            int holes=(3*s-(186-4*b))/2;
            for(int u=(b+2)/3;u<=s;u++){
                if(u<11)abort();
                int idx=0;long long good=0,left=0;reuse=mixed=0;
                for(auto rec:reps[u]){
                    try{
                        check();
                        if(covers(rec.e,u,b,holes))good+=rec.w;
                        else{
                            left+=rec.w;
                            if(printed<3){
                                // Turn a failed sufficient test into an actual
                                // fine candidate, not an alleged zero coefficient.
                                U E=rec.e;for(int i=0;wt(E)<s;i++)E|=1u<<i;
                                int slack=3*s-(186-4*b);
                                printf("FINE_TRIAL s=%d",s);
                                for(int i=0;i<25;i++){
                                    int B=((rec.e>>i)&1)+((badK>>i)&1)+((badJ>>i)&1);
                                    int r=(E>>i&1)?3:0,take=min(slack,B?r:max(0,r-1));
                                    r-=take;slack-=take;printf(" %d",4*B+r);
                                }
                                if(slack)abort();printf("\n");++printed;
                            }
                        }
                    }catch(Stop){
                        printf("PARTIAL s=%d b=%d u=%d next=%d closed=%lld unresolved=%lld\n",
                               s,b,u,idx,good,left);return 0;
                    }
                    ++idx;
                }
                if(good+left!=choose(25,u))abort();misses+=left;
                printf("DONE q=16 s=%d b=%d u=%d holes=%d closed=%lld unresolved=%lld reuse_orbits=%lld mixed_checks=%lld\n",
                       s,b,u,holes,good,left,reuse,mixed);fflush(stdout);
            }
        }
        printf("LAYER q=16 s=%d min_quarter_total=%d unresolved_support_cases=%lld\n",s,minb,misses);
        fflush(stdout);
        if(misses)break;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "caps.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p/"caps.cc"), "-o", str(p/"caps")], check=True)
    out = subprocess.check_output([str(p/"caps")], timeout=275, text=True)
    print(out, flush=True)

import numpy as np
import networkx as nx
A = np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
P = (np.arange(32)[:,None]>>np.arange(5))&1
for line in out.splitlines():
    if not line.startswith("FINE_TRIAL"): continue
    M = np.array(list(map(int,line.split()[2:]))).reshape((5,5))
    assert np.count_nonzero(M)==int(line.split()[1].split("=")[1])
    assert M.sum()==186 and M.min()>=0 and M.max()<=15
    def margins(caps):
        ans=[]
        for b in range(int(caps[1])+1):
            for c in range(b%16,int(caps[2])+1,16):
                for d in range(b%16,int(caps[3])+1,16):
                    for e in range((-2*b)%16,int(caps[4])+1,16):
                        a=96-b-c-d-e
                        if 0<=a<=caps[0]:
                            v=(a,b,c,d,e)
                            assert not np.any((v@A)%16)
                            ans.append(v)
        return sorted(ans)
    R,C=margins(M.sum(1)),margins(M.sum(0))
    rect=P@M;cuts=bytearray();pair=None
    for r in R:
        ri=P@r
        for c in C:
            bad=np.flatnonzero(ri>np.minimum(rect,c).sum(axis=1))
            if not len(bad):pair=r,c;break
            cuts.append(int(bad[0]))
        if pair:break
    if not pair:
        print("VERIFIED N96=0",M.tolist(),len(R),len(C),
              "lexicographic R-major row-mask table",
              base64.b85encode(zlib.compress(cuts,9)).decode())
        break
    r,c=pair
    G=nx.DiGraph()
    for i in range(5):
        G.add_edge(10,i,capacity=r[i]);G.add_edge(i+5,11,capacity=c[i])
        for j in range(5):G.add_edge(i,j+5,capacity=int(M[i,j]))
    val,fl=nx.maximum_flow(G,10,11)
    Z=np.array([[fl[i][j+5] for j in range(5)] for i in range(5)])
    assert val==Z.sum()==96 and np.all((0<=Z)&(Z<=M))
    assert not np.any((Z.sum(0)@A)%16) and not np.any((Z.sum(1)@A)%16)
    print("VERIFIED POSITIVE",M.tolist(),"selection",Z.tolist(),"indexed choices for selection",
          math.prod(math.comb(int(m),int(z)) for m,z in zip(M.flat,Z.flat)))
```
