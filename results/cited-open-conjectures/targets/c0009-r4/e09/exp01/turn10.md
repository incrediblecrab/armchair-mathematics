```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Degree-25 branch, with arbitrary Q/S interleaving and a marked q in Q
# blue to all of S. Test necessary conditions BEFORE placing the 22 other
# vertices. Core order is linear; only the blue perimeter tests use arcs.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using U=unsigned;
using G=array<U,18>;
constexpr U all=(1u<<18)-1;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
U between(int i,int j){return (bit(j)-1)&~(bit(i+1)-1);}
bool redpath(const G &r){
    int R[18];fill_n(R,18,1);
    for(int i=16;i>=0;--i){
        int L=1;
        for(int j=i+1;j<18;++j)if(r[i]&bit(j)){
            int old=L; L=max(L,1+R[j]); R[j]=max(R[j],1+old);
            if(L>=10 || R[j]>=10)return true;
        }
    }
    return false;
}
void edge(G &g,int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
struct Demand{int i,j,k;};
// Exact feasibility of delta_i+delta_j>=k, delta_anchor=0,
// nonnegative integer deficits, sum(delta)<=8. Branch only as needed
// on a single violated inequality; every feasible allocation dominates
// at least one distribution of just its shortfall.
bool distribute(const vector<Demand>& cons,int anchor,array<int,18>&d,int budget){
    int need=0,i=-1,j=-1;
    U used=0;int matching=0;
    for(auto c:cons){
        int k=c.k-d[c.i]-d[c.j];
        if(k>budget)return false;
        if(k>0 && !(used&(bit(c.i)|bit(c.j)))){
            matching+=k;used|=bit(c.i)|bit(c.j);
            if(matching>budget)return false;
        }
        if(k>need){need=k;i=c.i;j=c.j;}
    }
    if(!need)return true;
    int a=(j==anchor?need:0),b=(i==anchor?0:need);
    for(int t=a;t<=b;++t){
        d[i]+=t;d[j]+=need-t;
        bool ok=distribute(cons,anchor,d,budget-need);
        d[i]-=t;d[j]-=need-t;
        if(ok)return true;
    }
    return false;
}
bool p4(const G&b,int i,int j){
    U a=b[i]&between(i,j),z=b[j]&between(i,j);
    while(a){int v=lb(a);a&=a-1;if(b[v]&z&between(v,j))return true;}
    return false;
}
struct Res{long long words=0,marked=0; array<long long,19> runs{};};
int main(){
    const int widths[]={40,24,22,21,20,19,18};
    array<Res,7> out{}; long long tried=0;
    for(U q=0;q<=all;++q){
        if(pc(q)!=9)continue;
        U s=all^q;
        G r{},forced{};
        int runs=1;
        for(int i=0;i<18;++i){
            r[i]=((q&bit(i))?q:s)^bit(i);
            if(i && bool(q&bit(i))!=bool(q&bit(i-1)))++runs;
        }
        // Every individually impossible red cross-edge is necessarily blue.
        // This includes the unit Q+outsider and S+outsider path clauses.
        for(int i=0;i<18;++i)for(int j=i+1;j<18;++j)if(!(r[i]&bit(j))){
            edge(r,i,j);
            if(redpath(r))edge(forced,i,j);
            r[i]^=bit(j);r[j]^=bit(i);
        }
        bool survives[7]={};
        for(U marks=q;marks;marks&=marks-1){
            int a=lb(marks);++tried;
            G b=forced;
            for(U v=s;v;v&=v-1)edge(b,a,lb(v));
            // For a core vertex i, delta_i=25-deg_blue(i).
            // It has precisely 6+delta_i red neighbors outside its own
            // 9-clique. For same-clique i,j the common blue neighborhood
            // therefore has at least 19-delta_i-delta_j members.
            //
            // If opposite arcs both contain a common neighbor, common
            // neighbors on EACH arc form a red clique: a blue edge there
            // and one common neighbor on the opposite arc give a blue C5.
            // Thus the total is <=18. This test needs no window hypothesis.
            int D[18][18]{}, inside[18][18]{}, exterior[18][18]{};
            bool chain[18][18]{};
            for(int i=0;i<18;++i)for(int j=i+1;j<18;++j){
                U mid=between(i,j),common=b[i]&b[j];
                inside[i][j]=pc(common&mid);
                exterior[i][j]=pc(common&~mid);
                if(inside[i][j] && exterior[i][j]){
                    assert(r[i]&bit(j));
                    D[i][j]=1;
                }
                chain[i][j]=p4(b,i,j);
            }
            for(int id=0;id<7;++id){
                int w=widths[id],outside=40-w;
                vector<Demand> c;
                bool bad=false;
                for(int i=0;i<18&&!bad;++i)for(int j=i+1;j<18;++j){
                    int k=D[i][j];
                    // Put Q union S in any window of width w. Every one
                    // of the 40-w exterior vertices lies on the cyclic arc
                    // complementary to (i,j). At least outside-12-d_i-d_j
                    // of them see BOTH endpoints, regardless of which
                    // clique contains each endpoint.
                    if(inside[i][j]){
                        // These common neighbors, together with the known
                        // core common neighbors on that arc, form a clique.
                        k=max(k,outside-12+exterior[i][j]-9);
                    }
                    if(chain[i][j]){
                        // A forward blue path on four core vertices can
                        // have NO common exterior neighbor at its extremes.
                        k=max(k,outside-12);
                    }
                    if(k>8){bad=true;break;}
                    if(k>0)c.push_back({i,j,k});
                }
                if(bad)break;
                array<int,18>d{};
                if(!distribute(c,a,d,8))break;
                survives[id]=true;++out[id].marked;++out[id].runs[runs];
            }
        }
        for(int id=0;id<7;++id)out[id].words+=survives[id];
    }
    assert(tried==48620LL*9);
    printf("48620 unrestricted labeled words, %lld marked word/anchor pairs\n",tried);
    for(int id=0;id<7;++id){
        printf("width <=%d: pass words %lld, marked %lld; marked by number of runs:",
               widths[id],out[id].words,out[id].marked);
        for(int j=2;j<=18;++j)if(out[id].runs[j])printf(" %d:%lld",j,out[id].runs[j]);
        puts("");
    }
}
'''
with TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"core.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(p/"core.cpp"),"-o",str(p/"core")],check=True)
    subprocess.run([str(p/"core")],check=True)
```
