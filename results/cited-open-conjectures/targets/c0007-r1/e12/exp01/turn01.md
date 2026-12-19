```python
from pathlib import Path
from tempfile import mkdtemp
import shutil, subprocess

work = Path(mkdtemp(prefix="ap6_four_roots_"))
print("Workspace:", work, flush=True)
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <tuple>
using namespace std;

using U = unsigned;
int pc(U x) { return __builtin_popcount(x); }
int hi(U x) { return 31-__builtin_clz(x); }
U below(int i) { return (1u<<i)-1; }
U R[14], B[14];
uint64_t nodes[14], extensions[14];
unsigned char pack6[64][64];

struct Stat { unsigned char lo=255, hi=0; };
Stat tab[5][5][11][5][5][1024];
FILE *cat[13];
struct Mask { uint64_t low; unsigned char high; };

void record(int n, int blue, Mask m) {
    ++nodes[n];
    if(n>=10 && n<=12) {
        fwrite(&m.low,8,1,cat[n]);
        if(n==12) fwrite(&m.high,1,1,cat[n]);
    }
    for(int j=1;j<n;++j) {
        for(U left=R[j]&below(j);left;left&=left-1) {
            int i=__builtin_ctz(left);
            // In the common red neighbourhood of the complementary anchors,
            // the two disjoint singleton cliques with their roots are N_R(j), N_R(i).
            U A=R[j], C=R[i], both=A|C;
            assert(!(A&C));
            int a=pc(A)-1, c=pc(C)-1, t=n-2-a-c;
            if(a>4 || c>4 || t>10) continue;
            int ri=pc(A&below(i)), rj=pc(C&below(j));
            int word=pack6[both&63][A&63] |
                     (int(pack6[both>>6][A>>6])<<pc(both&63));
            // The six pair residual edge sets are disjoint. Root incidences
            // and singleton-internal edges are charged separately.
            int residual=blue-(a+c+2*t)-a*(a-1)/2-c*(c-1)/2;
            assert(residual>=0);
            Stat &z=tab[a][c][t][ri][rj][word];
            z.lo=min<int>(z.lo,residual); z.hi=max<int>(z.hi,residual);
        }
    }
}

void visit(int n,int blue,U active,U blocked,Mask m);

void extend(int n,int blue,U active,U blocked,Mask m,U red,U choices) {
    // Enumerate each possible red neighbourhood of the new last vertex once.
    // It must be a clique in the old blue graph.
    ++extensions[n];
    U all=below(n), b=all^red;
    if(!(blocked & (b & (b-1)))) {
        U eligible=b&active;
        U newblocked=blocked | (eligible ? b&below(hi(eligible)) : 0u);
        Mask k=m;
        int shift=n*(n-1)/2;
        if(shift<64) {
            k.low |= uint64_t(red)<<shift;
            if(shift>48) k.high |= red>>(64-shift);
        } else if(shift<72) k.high |= red<<(shift-64);
        R[n]=red; B[n]=b;
        for(int i=0;i<n;++i) {
            if(red>>i&1) R[i]|=1u<<n; else B[i]|=1u<<n;
        }
        visit(n+1,blue+pc(b),active|b,newblocked,k);
        for(int i=0;i<n;++i) { R[i]&=all; B[i]&=all; }
    }
    while(choices) {
        int i=__builtin_ctz(choices);
        choices&=choices-1;
        extend(n,blue,active,blocked,m,red|(1u<<i),choices&B[i]);
    }
}
void visit(int n,int blue,U active,U blocked,Mask m) {
    if(n==13) { ++nodes[n]; return; }
    record(n,blue,m);
    // active: c has an old blue cd with c<d.
    // blocked: b has old b<c<d<e with be,ce,cd blue.
    // Appending f fails exactly when a blocked b and an earlier a both see f blue.
    extend(n,blue,active,blocked,m,0,below(n));
}
int main() {
    for(U s=0;s<64;++s) for(U v=0;v<64;++v) {
        int k=0;
        for(int i=0;i<6;++i) if(s>>i&1) {
            pack6[s][v] |= ((v>>i)&1)<<k; ++k;
        }
    }
    for(int n=10;n<=12;++n) {
        char fn[24]; sprintf(fn,"catalogue%d.bin",n);
        cat[n]=fopen(fn,"wb"); assert(cat[n]);
    }
    visit(0,0,0,0,{0,0});
    for(int n=10;n<=12;++n) fclose(cat[n]);
    for(int n=0;n<=13;++n)
        printf("n=%d avoiders=%llu triangle-free extensions tested=%llu\n",n,
               (unsigned long long)nodes[n],(unsigned long long)extensions[n]);
    assert(nodes[10]==3606865 && nodes[11]==288512 && nodes[12]==301 && nodes[13]==0);
    FILE *f=fopen("rooted.tsv","w"); assert(f);
    for(int a=0;a<=4;++a) for(int c=0;c<=4;++c) for(int t=0;t<=10;++t) {
        int count=0, lo=255, hh=0;
        for(int i=0;i<=a;++i) for(int j=0;j<=c;++j)
            for(int w=0;w<(1<<(a+c+2));++w) {
                Stat z=tab[a][c][t][i][j][w];
                if(z.lo==255) continue;
                fprintf(f,"%d %d %d %d %d %d %d %d\n",a,c,t,i,j,w,z.lo,z.hi);
                ++count; lo=min<int>(lo,z.lo); hh=max<int>(hh,z.hi);
            }
        if(a==4 && c==4 && t<=2)
            printf("singleton sizes 4,4; doubles=%d: %d ordered marked projections, residual range %d..%d\n",
                   t,count,lo,hh);
    }
    fclose(f);
}
'''
(work / "pairs.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert cc, "C++ compiler unavailable"
subprocess.run([cc, "-O3", "-std=c++17", "pairs.cpp", "-o", "pairs"], cwd=work, check=True)
subprocess.run([str(work / "pairs")], cwd=work, check=True, timeout=275)
print("Catalogue encoding: little-endian column-major red bits j*(j-1)//2+i for i<j; 8,8,9 bytes at n=10,11,12.")
```
