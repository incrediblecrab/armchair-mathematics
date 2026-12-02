```python
import os
import shutil
import subprocess
import tempfile

source = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U = uint64_t;
using Rows = array<U,8>;
using Table = array<array<U,128>,5>;
int pc(U x) { return __builtin_popcountll(x); }
int hi(U x) { return 63-__builtin_clzll(x); }
U bit(int i) { return U(1)<<i; }

Rows padding{}, row[128];
U ranks[4]{}, incompatible[35]{};
vector<int> triples;
int index_of[128], cm[35], dm[35], pin, smallrank;
vector<Table> group;
uint64_t classes, nodes, pruned;
bool found;

Rows join(Rows a, const Rows &b) {
    for(int j=0;j<8;j++) a[j]|=b[j];
    return a;
}
U shattered(const Rows &a) {
    return a[0]&a[1]&a[2]&a[3]&a[4]&a[5]&a[6]&a[7];
}
int weight(U h) {
    return 105*pc(h&ranks[0])+90*pc(h&ranks[1])+
           70*pc(h&ranks[2])+42*pc(h&ranks[3]);
}
void init() {
    int pos=0;
    for(int j=0;j<=3;j++) for(int s=0;s<128;s++) if(pc(s)==j) {
        U b=bit(pos++);
        ranks[j]|=b;
        for(int p=1<<j;p<8;p++) padding[p]|=b;
        for(int a=0;a<128;a++) {
            int p=0,k=0;
            for(int i=0;i<7;i++) if(s&(1<<i)) p|=((a>>i)&1)<<(k++);
            row[a][p]|=b;
        }
    }
    assert(pos==64 && !shattered(padding));
    for(int a=0;a<128;a++) if(pc(a)==3) {
        index_of[a]=triples.size();
        triples.push_back(a);
    }
    for(int i=0;i<35;i++) for(int j=0;j<35;j++)
        if(!(triples[i]&triples[j])) incompatible[i]|=bit(j);
}
void make_group() {
    group.clear();
    array<int,7> p={0,1,2,3,4,5,6};
    do {
        auto image=[&](int a) {
            int b=0;
            for(int i=0;i<7;i++) if(a&(1<<i)) b|=1<<p[i];
            return b;
        };
        if(image(7)!=7 || image(pin)!=pin) continue;
        group.emplace_back();
        Table &t=group.back();
        for(int b=0;b<5;b++) {
            t[b][0]=0;
            for(int x=1;x<128;x++) {
                int i=7*b+__builtin_ctz(x);
                t[b][x]=t[b][x&(x-1)]|bit(index_of[image(triples[i])]);
            }
        }
    } while(next_permutation(p.begin(),p.end()));
    assert(group.size()==(pin==0?144u:48u));
}
bool canonical(U c) {
    int b[5];
    for(int i=0;i<5;i++) b[i]=(c>>(7*i))&127;
    for(const Table &t:group)
        if((t[0][b[0]]|t[1][b[1]]|t[2][b[2]]|t[3][b[3]]|t[4][b[4]])>c)
            return false;
    return true;
}
void witness(U c,U d) {
    vector<int> f;
    for(int i=0;i<35;i++) {
        if(c&bit(i)) f.push_back(cm[i]);
        if(d&bit(i)) f.push_back(dm[i]);
    }
    int h[4]{};
    for(int a:f) {
        assert((a&7)!=pin);
        for(int b:f) assert(a==b || (a&b)!=a);
    }
    for(int s=0;s<128;s++) if(pc(s)<=3) {
        bool hit[128]{};
        for(int a:f) hit[a&s]=true;
        int n=0;
        for(bool v:hit) n+=v;
        h[pc(s)]+=(n==(1<<pc(s)));
    }
    int score=105*h[0]+90*h[1]+70*h[2]+42*h[3]-105*int(f.size());
    assert(score<=-14);
    printf("WITNESS pin=%d size=%zu h=%d,%d,%d,%d score=%d masks=",
           pin,f.size(),h[0],h[1],h[2],h[3],score);
    for(int a:f) printf(" %d",a);
    puts(""); fflush(stdout);
    found=true;
}
void search_d(U c,U d,U optional,int nc,int nd,int left,const Rows &r) {
    if(found) return;
    ++nodes;
    // Rank 3 is designated the smaller side in a tie.
    if(nd+left<nc+(smallrank==4)) return;
    int w=weight(shattered(r));
    if(w-105*(nc+nd+left)>-14) { ++pruned; return; }
    if(nd>=nc+(smallrank==4) && w-105*(nc+nd)<=-14) {
        witness(c,d);
        return;
    }
    if(!optional) return;
    int i=hi(optional);
    U b=bit(i);
    optional^=b;
    search_d(c,d|b,optional,nc,nd+1,left-1,join(r,row[dm[i]]));
    search_d(c,d,optional,nc,nd,left-1,r);
}
void search_c(U c,U later,U pool,int nc,const Rows &r) {
    if(found || pc(pool)<nc+(smallrank==4) || !canonical(c)) return;
    ++classes;
    search_d(c,0,pool,nc,0,pc(pool),r);
    // Each prefix of the numerically greatest orbit image is canonical:
    // taking the k highest bits maximizes the k-subset of every image.
    while(later && !found) {
        int i=hi(later);
        U b=bit(i);
        later^=b;
        search_c(c|b,later,pool&~incompatible[i],nc+1,join(r,row[cm[i]]));
    }
}
int main() {
    init();
    for(pin=0;pin<=1;pin++) {
        make_group();
        found=false;
        for(smallrank=3;smallrank<=4 && !found;smallrank++) {
            U ca=0,da=0;
            for(int i=0;i<35;i++) {
                cm[i]=smallrank==3?triples[i]:(127^triples[i]);
                dm[i]=127^cm[i];
                if((cm[i]&7)!=pin) ca|=bit(i);
                if((dm[i]&7)!=pin) da|=bit(i);
            }
            classes=nodes=pruned=0;
            search_c(0,ca,da,0,padding);
            printf("pin=%d smaller_rank=%d allowed=%d,%d canonical_small_sides=%llu "
                   "D_nodes=%llu deficit_prunes=%llu status=%s\n",
                   pin,smallrank,pc(ca),pc(da),(unsigned long long)classes,
                   (unsigned long long)nodes,(unsigned long long)pruned,
                   found?"SAT":"UNSAT");
            fflush(stdout);
        }
    }
}
"""
with tempfile.TemporaryDirectory() as tmp:
    src, exe = (os.path.join(tmp, name) for name in ("search.cpp", "search"))
    with open(src, "w") as f:
        f.write(source)
    cxx = shutil.which("g++") or shutil.which("clang++")
    if not cxx:
        print("No C++ compiler; use a Python SAT encoding next.")
    else:
        subprocess.run([cxx, "-O3", "-march=native", "-std=c++17", src, "-o", exe],
                       check=True)
        subprocess.run([exe], check=True)
```
