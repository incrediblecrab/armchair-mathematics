```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# In the degree-25 construction, S is not just blue to the marked a in Q:
# it is a FULL RANK in N_blue(a). The other 16 neighbors occupy two ranks
# of sizes 7+9, 8+8, or 9+7. Exploit this before placing the exterior.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
using namespace std;
using U=unsigned;
using G=array<U,18>;
constexpr U ALL=(1u<<18)-1;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
U mid(int i,int j){return (bit(j)-1)&~(bit(i+1)-1);}
void edge(G&g,int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
bool path(const G&r){
    int R[18];fill_n(R,18,1);
    for(int i=16;i>=0;--i){
        int L=1;
        for(int j=i+1;j<18;++j)if(r[i]&bit(j)){
            int old=L; L=max(L,1+R[j]);R[j]=max(R[j],1+old);
            if(L>=10||R[j]>=10)return true;
        }
    }
    return false;
}
struct Word{
    U q,s; G own{},R{},B{};
    U req[18][2]{};
    Word(U Q):q(Q),s(ALL^Q){
        for(int i=0;i<18;++i){
            own[i]=(q&bit(i))?q:s;
            R[i]=own[i]^bit(i);
            U z=(ALL^own[i])|bit(i);
            int v[10],n=0;
            while(z){v[n++]=lb(z);z&=z-1;}
            int p[]={0,9,1,8,2,7,3,6,4,5};
            for(int f=0;f<2;++f){
                auto at=[&](int h){return v[f?9-p[h]:p[h]];};
                for(int h=0;h<10;++h)if(at(h)==i){
                    if(h)req[i][f]|=bit(at(h-1));
                    if(h<9)req[i][f]|=bit(at(h+1));
                }
            }
        }
        for(int i=0;i<18;++i)for(int j=i+1;j<18;++j)if(!(own[i]&bit(j))){
            edge(R,i,j);
            if(path(R))edge(B,i,j);
            R[i]^=bit(j);R[j]^=bit(i);
        }
    }
    bool check(int a,int sr,array<int,3> sz,array<int,3> ext,int holes){
        int ne=ext[0]+ext[1]+ext[2];
        assert(ne>=15 && ne<=16 && ext[sr]==0);
        // Every q!=a has at most 6+delta_q <= 14 red neighbors outside Q.
        // Hence it sees at least one exterior member of N_blue(a).
        // Rank zero = sources, rank two consists of sinks. All sinks
        // together are a red clique, so at most 9-sz[2] others are sinks.
        int re[18]{}, lower=0,higher=0,baseDef=0;
        for(int h=0;h<3;++h){
            if(h<sr)lower+=ext[h];
            if(h>sr)higher+=ext[h];
        }
        for(U t=s;t;t&=t-1){
            int i=lb(t);
            re[i]=i>a?lower:higher;
            baseDef+=max(0,re[i]-6);
        }
        if(baseDef>8)return false;
        int extDef=0;
        for(int h=0;h<3;++h)if(ext[h]){
            int nred=pc(s&(h<sr?~(bit(a+1)-1):bit(a)-1));
            extDef+=ext[h]*max(0,sz[h]-1+nred-14);
        }
        if(baseDef+extDef>8)return false;

        G r=R,b=B;
        for(U t=s;t;t&=t-1)edge(b,a,lb(t));
        for(;;){
            bool changed=false;
            auto add=[&](G&g,int i,int j){
                if(!(g[i]&bit(j))){edge(g,i,j);changed=true;}
            };
            for(int i=0;i<18;++i)for(U clause:req[i]){
                U possible=clause&~r[i];
                if(!possible)return false;
                if(pc(possible)==1)add(b,i,lb(possible));
            }
            // Any two core endpoints share an exterior blue neighbor:
            // (22-holes)-12-d_i-d_j >= 1. Hence no increasing blue P4.
            bool pred[18]{},succ[18]{},pp[18]{},ss[18]{};
            for(int i=0;i<18;++i){
                pred[i]=bool(b[i]&(bit(i)-1));
                succ[i]=bool(b[i]&~(bit(i+1)-1));
            }
            for(int i=0;i<18;++i){
                for(U t=b[i]&(bit(i)-1);t;t&=t-1)pp[i]|=pred[lb(t)];
                for(U t=b[i]&~(bit(i+1)-1);t;t&=t-1)ss[i]|=succ[lb(t)];
            }
            for(int i=0;i<18;++i)for(int j=i+1;j<18;++j)
                if(pp[i]||ss[j]||(pred[i]&&succ[j]))add(r,i,j);

            U mandatorySinks=0;
            for(U t=q^bit(a);t;t&=t-1){
                int i=lb(t);
                if(i>a && sr!=0){
                    for(U z=s&mid(a,i);z;z&=z-1)add(r,i,lb(z));
                }
                if(i<a)mandatorySinks|=b[i]&s&mid(i,a);
            }
            int occupied=sr==2?0:pc(mandatorySinks);
            if(occupied>9-sz[2])return false;
            if(sr!=2 && occupied==9-sz[2]){
                for(U t=q&(bit(a)-1);t;t&=t-1){
                    int i=lb(t);
                    for(U z=s&mid(i,a)&~mandatorySinks;z;z&=z-1)add(r,i,lb(z));
                }
            }
            int maxSink=min(ne,ext[2]+9-sz[2]-occupied);
            int d[18]{},rc[18]{},spent=extDef;
            for(int i=0;i<18;++i){
                if(b[i]&r[i])return false;
                rc[i]=pc(r[i]&~own[i]);
                int er=re[i];
                if((q&bit(i)) && i!=a){
                    U opp=s&(i>a?mid(a,i):mid(i,a));
                    if(b[i]&opp)er=max(er,ne-(i>a?maxSink:ext[0]));
                }
                d[i]=max(0,rc[i]+er-6);
                spent+=d[i];
            }
            if(d[a]||spent>8)return false;
            // Test tentative blue edges against the same deficit lower
            // bound. Their reverse (red) is forced if they cannot fit.
            for(U t=q^bit(a);t;t&=t-1){
                int i=lb(t);
                U opp=s&(i>a?mid(a,i):mid(i,a));
                int de=max(0,rc[i]+ne-(i>a?maxSink:ext[0])-6);
                if(spent-d[i]+de>8)
                    for(U z=opp;z;z&=z-1)add(r,i,lb(z));
            }
            for(int i=0;i<18;++i)for(U t=own[i]&~(bit(i+1)-1);t;t&=t-1){
                int j=lb(t); U arc=mid(i,j);
                U outside=b[i]&b[j]&~arc;
                int shared=pc(r[i]&r[j]&~own[i]);
                // A common inside vertex forces all common exterior
                // vertices into one red clique. Count only known reds.
                int mx=8-spent+d[i]+d[j];
                int maxi=holes+pc(arc&~own[i]&~(r[i]|r[j]));
                int need=max({1+shared,10+shared-maxi,1-holes+rc[i]+rc[j]});
                if(need>mx){
                    for(U z=b[i]&arc;z;z&=z-1)add(r,j,lb(z));
                    for(U z=b[j]&arc;z;z&=z-1)add(r,i,lb(z));
                }else if(b[i]&b[j]&arc){
                    for(U z=outside;z;z&=z-1){
                        int v=lb(z);
                        if(4-holes+rc[i]+rc[j]+rc[v]>mx+d[v])return false;
                    }
                }
            }
            if(path(r))return false;
            if(!changed)return true;
        }
    }
};
int main(){
    long long pass[2]{},words[2]{},byrank[2][3]{},bypos[2][10]{},
              bysize[2][3][3]{},sole[2][3]{};
    for(U q=0;q<=ALL;++q){
        if(pc(q)!=9)continue;
        Word w(q);bool any[2]{};
        for(U t=q;t;t&=t-1){
            int a=lb(t);
            for(int holes=0;holes<=1;++holes){
                int mask=0;
                for(int sr=0;sr<3;++sr){
                    int j=(sr==0?1:0),k=3-j-sr;
                    for(int m=7;m<=9;++m){
                        array<int,3> sz{};sz[sr]=9;sz[j]=m;sz[k]=16-m;
                        bool ok=false;
                        // No hole, a nonneighbor hole, or one of either
                        // other rank in the window. Union, not multiplicity.
                        for(int omit=-1;omit<3 && !ok;++omit){
                            if(omit>=0 && (!holes || omit==sr))continue;
                            auto ext=sz;ext[sr]=0;if(omit>=0)--ext[omit];
                            ok=w.check(a,sr,sz,ext,holes);
                        }
                        if(ok){mask|=bit(sr);++bysize[holes][sr][m-7];}
                    }
                }
                if(mask){
                    ++pass[holes];any[holes]=true;
                    ++bypos[holes][pc(w.s&(bit(a)-1))];
                    for(int h=0;h<3;++h)if(mask&bit(h)){
                        ++byrank[holes][h];
                        if(pc(mask)==1)++sole[holes][h];
                    }
                }
            }
        }
        for(int h=0;h<2;++h)words[h]+=any[h];
    }
    for(int h=0;h<2;++h){
        printf("width <=%d: surviving words %lld, marked pairs %lld / 437580\n",18+h,words[h],pass[h]);
        printf("by #S before marked a:");for(auto v:bypos[h])printf(" %lld",v);puts("");
        for(int r=0;r<3;++r){
            printf("S rank %d: union %lld, only viable rank %lld, split by smaller-index other rank size 7,8,9:",r,byrank[h][r],sole[h][r]);
            for(auto v:bysize[h][r])printf(" %lld",v);
            puts("");
        }
    }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"rank.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(p/"rank.cpp"),"-o",str(p/"rank")],check=True)
    subprocess.run([str(p/"rank")],check=True)
```
