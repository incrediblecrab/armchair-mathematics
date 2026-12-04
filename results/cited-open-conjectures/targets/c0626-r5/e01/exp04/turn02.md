```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
using U = unsigned;
int pc(U x) { return __builtin_popcount(x); }
int par(U x) { return __builtin_parity(x); }
array<int,8> m,anchor;
array<int,9> startpos;
vector<U> four,twelve;
long long systems=0, raw=0, reps=0, covered=0, four_only=0;
long long weightcount[9]={};
int maxused=0;
mt19937 gen(812835);
bool color(int v,U A){
    if(v<8){
        // XORing either label bit with an affine function of v preserves
        // every projected 4- and 12-zero. Normalize first-bit majorities.
        int top=anchor[v]?m[v]/2:m[v];
        for(int a=0;a<=top;++a)
            if(color(v+1,A|(((1u<<a)-1)<<startpos[v]))) return true;
        return false;
    }
    ++systems;
    U piv[24]={};
    int used=0;
    for(int stage=0; stage<2; ++stage){
        const auto &F=stage?twelve:four;
        for(U f:F){
            if(par(A&f)) continue;
            ++used;
            U row=(f<<1)|1;
            while(row>1){
                int j=31-__builtin_clz(row);
                if(!piv[j]) { piv[j]=row; break; }
                row^=piv[j];
            }
            if(row==1){
                maxused=max(maxused,used);
                if(!stage) ++four_only;
                return false;
            }
        }
    }
    U B=0;
    for(int j=1;j<=23;++j)
        if(par(piv[j]&((B<<1)|1))) B|=1u<<(j-1);
    int n12=0,n4=0;
    for(U f:twelve) n12+=!par(A&f)&&!par(B&f);
    for(U f:four) n4+=!par(A&f)&&!par(B&f);
    printf("CANDIDATE indexed N4=%d N12=%d; multiplicities in label order 00,01,10,11:\n",n4,n12);
    for(int i=0;i<8;++i){
        int n[4]={};
        for(int j=startpos[i];j<startpos[i+1];++j)
            n[((A>>j)&1)*2+((B>>j)&1)]++;
        printf("v=%d: %d %d %d %d\n",i,n[0],n[1],n[2],n[3]);
    }
    return true;
}
void make_masks(){
    four.clear(); twelve.clear();
    U coord[3]={};
    startpos[0]=0;
    for(int v=0;v<8;++v){
        startpos[v+1]=startpos[v]+m[v];
        for(U f=0;f<(1u<<m[v]);++f)
            if(pc(f)==4) four.push_back(f<<startpos[v]);
        for(int j=0;j<3;++j) if(v>>j&1)
            coord[j]|=((1u<<m[v])-1)<<startpos[v];
    }
    vector<U> bins[13*64];
    for(U h=0;h<(1u<<12);++h){
        U f=h<<11;
        int key=0;
        for(int j=0;j<3;++j) key|=(pc(f&coord[j])%4)<<(2*j);
        bins[64*pc(h)+key].push_back(f);
    }
    for(U f=0;f<(1u<<11);++f){
        int key=0;
        for(int j=0;j<3;++j) key|=((4-pc(f&coord[j])%4)%4)<<(2*j);
        for(U g:bins[64*(12-pc(f))+key]) twelve.push_back(f|g);
    }
    shuffle(twelve.begin(),twelve.end(),gen);
    array<int,8> order={0,1,2,3,4,5,6,7};
    sort(order.begin(),order.end(),[](int a,int b){
        return 16*(m[a]%2)+m[a]>16*(m[b]%2)+m[b];
    });
    anchor.fill(0);
    int bas[4]={};
    for(int v:order){
        int r=8|v;
        for(int j=3;j>=0;--j) if(r>>j&1){
            if(!bas[j]) {bas[j]=r;anchor[v]=1;break;}
            r^=bas[j];
        }
    }
}
int main(){
    // Six copies in one row always give a 4-zero; check this directly.
    int six=0;
    for(int L=0;L<4096;++L){
        bool ok=false;
        for(U f=0;f<64;++f) if(pc(f)==4){
            int x=0;
            for(int i=0;i<6;++i) if(f>>i&1) x^=(L>>(2*i))&3;
            if(!x) ok=true;
        }
        six+=ok;
    }
    printf("six-label strings containing a row 4-zero: %d/4096\n",six);
    if(six!=4096) return 1;
    array<int,3> p={0,1,2};
    vector<array<int,8>> perms;
    do{
        for(int t=0;t<8;++t){
            array<int,8> h;
            for(int v=0;v<8;++v){
                int w=t;
                for(int j=0;j<3;++j) w^=((v>>j)&1)<<p[j];
                h[v]=w;
            }
            perms.push_back(h);
        }
    }while(next_permutation(p.begin(),p.end()));
    const int limit=1679616; // 6^8
    vector<unsigned char> seen(limit);
    bool found=false,complete=true;
    auto begin=chrono::steady_clock::now();
    for(int code=0;code<limit;++code){
        int tmp=code,s=0;
        for(int i=0;i<8;++i){m[i]=tmp%6;tmp/=6;s+=m[i];}
        if(s!=23) continue;
        ++raw;
        if(seen[code]) continue;
        if(chrono::duration<double>(chrono::steady_clock::now()-begin).count()>240){
            complete=false; break;
        }
        for(const auto &h:perms){
            int image=0;
            for(int j=7;j>=0;--j) image=image*6+m[h[j]];
            if(!seen[image]) {++covered;seen[image]=1;}
        }
        ++reps;
        ++weightcount[count_if(m.begin(),m.end(),[](int n){return n>0;})];
        make_masks();
        if(color(0,0)){found=true;complete=false;break;}
    }
    printf("complete=%d found=%d orbit_reps=%lld profiles_in_visited_orbits=%lld raw_scanned=%lld\n",
           complete,found,reps,covered,raw);
    printf("reps by occupied vertices:");
    for(int i=0;i<=8;++i) printf(" %lld",weightcount[i]);
    printf("\nfirst-bit systems=%lld inconsistent_on_4_masks_alone=%lld max_equations_until_contradiction=%d\n",
           systems,four_only,maxused);
}
"""
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "search.cpp").write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if cc is None:
        print("No C++ compiler available")
    else:
        subprocess.run([cc, "-O3", "-std=c++17", str(p/"search.cpp"), "-o", str(p/"search")], check=True)
        subprocess.run([str(p/"search")], check=True, timeout=260)
```
