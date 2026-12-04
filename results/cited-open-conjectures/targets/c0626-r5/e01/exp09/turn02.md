```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from shutil import which

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
using namespace std;
constexpr int q=8, D=2*q-7, ALL=(1<<q)-1;
struct Fiber { int f,g,d; array<int,2*q> mask; };
vector<Fiber> types;
int id[6], conv[256][256], sols[8][256], deepest=-1;
long long cases=0, hist[9]={}, halfmiss=0, failures=0;

int profile(int t,int pos,int hi){
    int s=1;
    for(int i=0;i<6;i++){
        int r=(pos>>i&1)?t:(q-t)%q;
        int x=r+((hi>>i&1)?q:0);
        s=conv[s][types[id[i]].mask[x]];
        if(!s) break;
    }
    return sols[t][s];
}
int at_t(int t,int pos,int need){
    int got=0;
    for(int i=0;i<6;i++) for(int j=0;j<i;j++){
        got |= profile(t,pos,(1<<i)|(1<<j));
        if((got&need)==need) return need;
    }
    return got&need;
}
void record(int order,int pos,int h){
    if(order<=deepest) return;
    deepest=order;
    printf("new maximum first order %d, positive-sign mask %d, h %d; (a,b,delta):",order,pos,h);
    for(auto i:id){ auto &v=types[i]; printf(" (%d,%d,%d)",q-1-v.f,q-1-v.g,v.d); }
    puts(""); fflush(stdout);
}
void test(){
    ++cases;
    // At t=0, prefix/suffix convolution gives all six omissions.
    int pre[7]={1},suf=1;
    for(int i=0;i<6;i++) pre[i+1]=conv[pre[i]][types[id[i]].mask[q]];
    for(int i=5;i>=0;i--){
        if(conv[pre[i]][suf]&1){hist[1]+=80;record(1,7,0);return;}
        suf=conv[suf][types[id[i]].mask[q]];
    }
    // t=q/2 has the same six least residues for every sign partition.
    int got=at_t(4,7,ALL), need=ALL^got;
    hist[2]+=10*__builtin_popcount((unsigned)got);
    if(got) record(2,7,__builtin_ctz((unsigned)got));
    if(!need) return;
    halfmiss++;
    for(int pos=1;pos<64;pos+=2) if(__builtin_popcount((unsigned)pos)==3){
        int left=need;
        for(int t: {2,6,1,3,5,7}){
            int hit=at_t(t,pos,left), ord=(t&1)?8:4;
            hist[ord]+=__builtin_popcount((unsigned)hit);
            if(hit) record(ord,pos,__builtin_ctz((unsigned)hit));
            left ^= hit;
            if(!left) break;
        }
        if(left){ failures+=__builtin_popcount((unsigned)left); record(9,pos,__builtin_ctz((unsigned)left)); }
    }
}
void gen(int i,int first,int remaining){
    if(i==6){ if(remaining==0) test(); return; }
    for(int j=first;j<(int)types.size();j++){
        auto &v=types[j]; int cost=v.f+v.g;
        if(cost*(6-i)>remaining) break;
        if(i==5 && cost!=remaining) continue;
        id[i]=j; gen(i+1,j,remaining-cost);
    }
}
int main(){
    for(int a=0;a<256;a++) for(int b=0;b<256;b++)
        for(int i=0;i<8;i++) if(a>>i&1) conv[a][b]|=((b<<i)|(b>>(8-i)))&ALL;
    for(int t=0;t<q;t++) for(int s=0;s<=ALL;s++) for(int h=0;h<q;h++)
        if(s>>((-t*h)&7)&1) sols[t][s]|=1<<h;
    for(int w=0;w<=D;w++) for(int f=0;f<q;f++) for(int g=0;g<=f;g++) if(f+g==w)
        for(int d=0;d<=(f==g?q/2:q-1);d++){
            Fiber v{f,g,d,{}};
            for(int u=0;u<=q-1-f;u++) for(int y=0;y<=q-1-g;y++)
                v.mask[u+y]|=1<<((d*y)&7);
            types.push_back(v);
        }
    gen(0,0,D);
    printf("q=8 sorted six-fiber multisets=%lld; some h missed at both 0,4=%lld\n",cases,halfmiss);
    printf("10 sign partitions x 8 h per multiset; first-order histogram: 1:%lld 2:%lld 4:%lld 8:%lld; failed:%lld\n",
           hist[1],hist[2],hist[4],hist[8],failures);
    if(hist[1]+hist[2]+hist[4]+hist[8]+failures!=80*cases) return 1;
}
'''
with TemporaryDirectory() as td:
    p = Path(td)
    (p/"search.cpp").write_text(src)
    subprocess.run([which("c++") or "g++", "-std=c++17", "-O3",
                    str(p/"search.cpp"), "-o", str(p/"search")], check=True)
    subprocess.run([str(p/"search")], check=True)
```
