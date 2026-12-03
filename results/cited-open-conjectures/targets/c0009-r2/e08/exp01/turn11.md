```python
import shutil, subprocess, tempfile
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-hub-", dir=".")).resolve()
src = w/"hub.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using U = uint32_t;
U bit(int i){return U(1)<<i;}
struct G {
    int n=0;
    U r[29]{}, b[29]{};
    void red(int i,int j){r[i]|=bit(j); r[j]|=bit(i);}
    void blue(int i,int j){b[i]|=bit(j); b[j]|=bit(i);}
};

// Unit propagation for the actual subset clauses, not a heuristic:
// a new red edge is impossible iff the best prefix and suffix through
// one of its two directed transitions already make nine vertices.
bool close(G &g) {
    const int n=g.n;
    int L[29][29],R[29][29],P[29][29],Q[29][29];
    for(;;) {
        for(int i=0;i<n;++i) {
            if(g.r[i]&g.b[i]) return false;
            L[i][i]=R[i][i]=1;
        }
        for(int h=1;h<n;++h) for(int i=0,j=h;j<n;++i,++j) {
            int x=L[i+1][j],y=R[i][j-1];
            bool red=g.r[i]&bit(j);
            L[i][j]=red?max(x,y+1):x; R[i][j]=red?max(y,x+1):y;
            if(max(L[i][j],R[i][j])>8) return false;
        }
        for(int h=n-1;h>=0;--h) for(int i=0,j=h;j<n;++i,++j) {
            P[i][j]=i?max(P[i-1][j],(g.r[i-1]&bit(j))?1+Q[i-1][j]:0):0;
            Q[i][j]=j+1<n?max(Q[i][j+1],(g.r[i]&bit(j+1))?1+P[i][j+1]:0):0;
            if(i<j && max(P[i][j]+R[i][j-1],Q[i][j]+L[i+1][j])>=8)
                g.blue(i,j);
        }
        U more[29]{};
        for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
            U common=g.b[i]&g.b[j];
            if(!common) continue;
            U inside=bit(j)-bit(i+1);
            if((common&inside)&&(common&~inside)) return false;
            U opposite=common&inside ? ~inside:inside;
            more[i]|=g.b[j]&opposite&~bit(i);
            more[j]|=g.b[i]&opposite&~bit(j);
        }
        bool change=false;
        for(int i=0;i<n;++i) {
            if((g.r[i]|more[i])&g.b[i]) return false;
            U extra=more[i]&~g.r[i];
            if(extra) change=true;
            while(extra) {
                int j=__builtin_ctz(extra);
                g.red(i,j); extra&=extra-1;
            }
        }
        if(!change) return true;
    }
}

G insert(const G &g,int at) {
    G a;
    a.n=g.n+1;
    U low=bit(at)-1;
    for(int i=0;i<g.n;++i) {
        int j=i+(i>=at);
        a.r[j]=(g.r[i]&low)|((g.r[i]&~low)<<1);
        a.b[j]=(g.b[i]&low)|((g.b[i]&~low)<<1);
    }
    return a;
}
int main() {
    // At a degree-16 vertex u the in/out sides of the cyclic triangle
    // orientation are disjoint red eight-cliques. Enumerate their words
    // in the circular scan after u and all natural-order positions of u.
    // The complement of earlier-O/later-I pairs is forced red.
    long long tested=0,seeds=0,probes=0,okprobe=0,extended=0;
    long long before[28]{},after[28]{},bycut[17]{};
    map<int,long long> yedges,slotcount;
    for(unsigned w=0;w<65536;w++) {
        if(__builtin_popcount(w)!=8) continue;
        // A prefix with more I than O makes a red I*O* clique of >8.
        int bal=0; bool bad=false;
        for(int k=0;k<16;k++) {
            bal+=(w&bit(k))?1:-1; if(bal<0) bad=true;
        }
        if(bad) continue;
        for(int u=0;u<=16;u++) {
            ++tested;
            G g; g.n=17;
            int yy=0;
            for(int i=0;i<16;++i) {
                int a=(u+1+i)%17;
                g.blue(u,a);
                for(int j=i+1;j<16;++j) {
                    int b=(u+1+j)%17;
                    if((w&bit(i))&&!(w&bit(j))) ++yy;
                    else g.red(a,b);
                }
            }
            if(!close(g)) continue;
            ++seeds; ++bycut[u]; ++yedges[yy];
            // Coloring all yy eligible pairs blue attains this local
            // seed. Check both kinds of obstruction independently via
            // the rank and common-neighbor tests on the complete seed.
            G completion=g;
            for(int a=0;a<17;a++) for(int b=a+1;b<17;b++)
                if(!(g.r[a]&bit(b))) completion.blue(a,b);
            assert(close(completion));
            int best[2]={-100,-100},slots=0;
            for(int pos=0;pos<=17;pos++) for(int side=0;side<2;side++) {
                ++probes;
                G t=insert(g,pos);
                int hub=u+(u>=pos);
                t.red(hub,pos);
                // Common blue neighbors of u and this new red neighbor
                // may lie on only one circular side of the pair.
                for(int v=0;v<18;v++) if(v!=hub&&v!=pos) {
                    bool inside=(min(pos,hub)<v && v<max(pos,hub));
                    if(inside!=bool(side)) t.red(pos,v);
                }
                if(!close(t)) continue;
                ++okprobe; ++slots;
                int cap=17-__builtin_popcount(t.r[pos]);
                best[pos>u]=max(best[pos>u],cap);
            }
            ++slotcount[slots];
            if(slots) ++extended;
            for(int left=0;left<=11;left++) {
                int right=11-left,absolute=u+left;
                ++before[absolute];
                if((left&&best[0]<0)||(right&&best[1]<0)) continue;
                // X has eleven vertices and is blue-K4-free, so at
                // most floor(11^2/3)=40 edges. Also |B|>=210.
                if(16 + yy + left*best[0] + right*best[1] + 40 < 210)
                    continue;
                ++after[absolute];
            }
        }
    }
    printf("Catalan seed/cut tests %lld; exact feasible K17 hub templates %lld\n",tested,seeds);
    printf("feasible by natural hub index among 17:");
    for(auto x:bycut) printf(" %lld",x);
    printf("\npossible Y-Y blue edges (capacity:templates):");
    for(auto [k,v]:yedges) printf(" %d:%lld",k,v);
    printf("\nK18 gap/side probes %lld; not refuted by propagation %lld; templates with a surviving probe %lld\n",probes,okprobe,extended);
    printf("surviving probe counts per template (count:frequency):");
    for(auto [k,v]:slotcount) printf(" %d:%lld",k,v);
    printf("\nK28 template/position pairs before and after the necessary edge-capacity test:\n");
    long long sb=0,sa=0;
    for(int i=0;i<28;i++) {
        printf("%d:%lld/%lld ",i,before[i],after[i]); sb+=before[i];sa+=after[i];
        assert(before[i]==before[27-i]&&after[i]==after[27-i]);
    }
    printf("\ntotals %lld/%lld\n",sb,sa);
}
''')
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler, "C++ compiler unavailable"
exe=w/"hub"
subprocess.run([compiler,"-O3","-std=c++17",str(src),"-o",str(exe)],check=True,timeout=20)
subprocess.run([str(exe)],check=True,timeout=260)
```
