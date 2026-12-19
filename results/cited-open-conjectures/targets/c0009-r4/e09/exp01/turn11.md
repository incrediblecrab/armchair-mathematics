```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Concentrated degree-25 cores. Keep both clique orders unrestricted.
# For width 18 or 19, at least 21 vertices are exterior. Each core
# vertex has just 6+delta red neighbors outside its own clique, so
# every core pair has a common exterior blue neighbor. In particular,
# no forward blue path of order four can occur anywhere in the core.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using U=unsigned;
using G=array<U,18>;
constexpr U ALL=(1u<<18)-1;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
U mid(int i,int j){return (bit(j)-1)&~(bit(i+1)-1);}
void edge(G& g,int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
bool redpath(const G&r){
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
struct Req{U mask;int k;};
bool distribute(const vector<Req>&req,U mark,array<int,18>&d,int budget){
    int best=0; U clamp=0,used=0;int disjoint=0;
    for(auto [mask,k]:req){
        U free=mask&~mark;
        for(U t=mask;t;t&=t-1)k-=d[lb(t)];
        if(k<=0)continue;
        if(!free || k>budget)return false;
        if(!(free&used)){
            used|=free;disjoint+=k;
            if(disjoint>budget)return false;
        }
        if(k>best || (k==best && pc(free)<pc(clamp))){best=k;clamp=free;}
    }
    if(!best)return true;
    // Spend one unit in a violated constraint. Monotonicity guarantees
    // some branch is dominated coordinatewise by any feasible solution.
    for(;clamp;clamp&=clamp-1){
        int i=lb(clamp);++d[i];
        bool ok=distribute(req,mark,d,budget-1);
        --d[i];if(ok)return true;
    }
    return false;
}
struct Cl{int i;U js;};
struct Word{
    U q,s; G own{},initR{},initB{}; vector<Cl> clauses;
    Word(U Q):q(Q),s(ALL^Q){
        for(int i=0;i<18;++i){own[i]=(bit(i)&q)?q:s;initR[i]=own[i]^bit(i);}
        for(int i=0;i<18;++i)for(int j=i+1;j<18;++j)
            if(!(own[i]&bit(j))){
                edge(initR,i,j);
                if(redpath(initR))edge(initB,i,j);
                initR[i]^=bit(j);initR[j]^=bit(i);
            }
        int p[10]={0,9,1,8,2,7,3,6,4,5};
        for(int i=0;i<18;++i){
            U tt=(ALL^own[i])|bit(i);int vs[10],n=0;
            for(U t=tt;t;t&=t-1)vs[n++]=lb(t);
            for(int flip=0;flip<2;++flip){
                auto at=[&](int h){return vs[flip?9-p[h]:p[h]];};
                for(int h=0;h<10;++h)if(at(h)==i){
                    U a=0;
                    if(h)a|=bit(at(h-1));
                    if(h<9)a|=bit(at(h+1));
                    clauses.push_back({i,a});
                }
            }
        }
    }
    int test(int anchor,int holes){
        G r=initR,b=initB;
        U mark=bit(anchor);
        for(U t=s;t;t&=t-1)edge(b,anchor,lb(t));
        for(;;){
            bool changed=false;
            auto add=[&](G&g,int i,int j){
                if(!(g[i]&bit(j))){edge(g,i,j);changed=true;}
            };
            for(auto [i,m]:clauses){
                U poss=m&~r[i];
                if(!poss)return 1;
                if(!(poss&(poss-1)))add(b,i,lb(poss));
            }
            bool pred[18]{},succ[18]{},pred2[18]{},succ2[18]{};
            for(int i=0;i<18;++i){
                pred[i]=bool(b[i]&(bit(i)-1));
                succ[i]=bool(b[i]&~(bit(i+1)-1));
            }
            for(int i=0;i<18;++i){
                for(U t=b[i]&(bit(i)-1);t;t&=t-1)pred2[i]|=pred[lb(t)];
                for(U t=b[i]&~(bit(i+1)-1);t;t&=t-1)succ2[i]|=succ[lb(t)];
            }
            for(int i=0;i<18;++i)for(int j=i+1;j<18;++j)
                if(pred2[i]||succ2[j]||(pred[i]&&succ[j]))add(r,i,j);
            int rc[18];array<int,18> d{};int spent=0;
            for(int i=0;i<18;++i){
                if(b[i]&r[i])return 2;
                rc[i]=pc(r[i]&~own[i]);
                d[i]=max(0,rc[i]-6);spent+=d[i];
            }
            if(d[anchor]||spent>8)return 3;
            vector<Req> req;
            struct Cond{int i,j,k;U arc;};
            vector<Cond> cond;
            for(int i=0;i<18;++i)for(U t=own[i]&~(bit(i+1)-1);t;t&=t-1){
                int j=lb(t); U arc=mid(i,j),other=ALL^own[i];
                U inside=b[i]&b[j]&arc;
                U outside=b[i]&b[j]&~arc;
                int shared=pc(r[i]&r[j]&other);
                int maxinside=holes+pc(arc&other&~(r[i]|r[j]));
                // >=19+shared-d_i-d_j common blue neighbors in total.
                // With a common neighbor on the interior arc, the common
                // neighbors on each arc are a red clique and hence <=9.
                int need=max(1+shared,10+shared-maxinside);
                cond.push_back({i,j,need,arc});
                if(!inside)continue;
                req.push_back({bit(i)|bit(j),need});
                // Each core common neighbor z on the exterior arc must
                // be red to every common strictly exterior vertex.
                // There are >=10-holes+rc_i+rc_j-d_i-d_j of the latter.
                for(U o=outside;o;o&=o-1){
                    int z=lb(o);
                    int k=4-holes+rc[i]+rc[j]+rc[z];
                    if(k>0)req.push_back({bit(i)|bit(j)|bit(z),k});
                }
            }
            // If a conditional demand cannot fit the deficit budget,
            // no opposite-clique vertex in this arc can see both endpoints.
            for(auto c:cond){
                int maxsum=8-spent+d[c.i]+d[c.j];
                if(c.k<=maxsum){
                    int reserved=0;U used=bit(c.i)|bit(c.j)|mark;
                    for(auto v:req){
                        U free=v.mask&~mark;
                        if(used&free)continue;
                        int k=v.k;
                        for(U z=v.mask;z;z&=z-1)k-=d[lb(z)];
                        if(k>0){reserved+=k;used|=free;}
                    }
                    maxsum-=reserved;
                }
                if(c.k<=maxsum)continue;
                for(U t=b[c.i]&c.arc;t;t&=t-1)add(r,c.j,lb(t));
                for(U t=b[c.j]&c.arc;t;t&=t-1)add(r,c.i,lb(t));
            }
            if(redpath(r))return 4;
            if(changed)continue;
            if(!distribute(req,mark,d,8-spent))return 5;
            // Hall is required for the blue graph across two full red
            // cliques. Check that the still-possible blue edges permit it.
            int mate[18];fill_n(mate,18,-1);
            auto aug=[&](auto&&self,int i,U& seen)->bool{
                for(U t=s&~r[i]&~seen;t;t&=t-1){
                    int j=lb(t);
                    if(seen&bit(j))continue;
                    seen|=bit(j);
                    if(mate[j]<0||self(self,mate[j],seen)){mate[j]=i;return true;}
                }
                return false;
            };
            for(U t=q;t;t&=t-1){U seen=0;if(!aug(aug,lb(t),seen))return 6;}
            return 0;
        }
    }
};
int main(){
    long long by[2][7]{},words[2]{},runs[2][19]{},both=0;
    for(U q=0;q<=ALL;++q){
        if(pc(q)!=9)continue;
        // Reversal preserves every test as a necessary condition, but
        // tie-breaking in propagation can change its strength; enumerate both.
        Word w(q);int nrun=1+pc((q^(q>>1))&(bit(17)-1));
        bool seen[2]{};
        for(U t=q;t;t&=t-1){
            int a=lb(t);
            int v=w.test(a,1);++by[1][v];
            if(v==0){seen[1]=true;++runs[1][nrun];}
            // A width-19 exclusion also excludes width 18.
            int z=v?v:w.test(a,0);
            ++by[0][z];
            if(z==0){seen[0]=true;++runs[0][nrun];}
        }
        for(int h=0;h<2;++h)words[h]+=seen[h];
    }
    for(int h=0;h<2;++h){
        printf("width <=%d: surviving words %lld; stages [pass, clique clause, color conflict/P4, vertex deficit, red path, joint deficit, Hall]:",18+h,words[h]);
        for(long long v:by[h])printf(" %lld",v);
        printf("\nmarked survivors by runs:");
        for(int r=2;r<=18;++r)if(runs[h][r])printf(" %d:%lld",r,runs[h][r]);
        puts("");
    }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"filter.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"filter.cpp"),"-o",str(p/"filter")],check=True)
    subprocess.run([str(p/"filter")],check=True)
```
