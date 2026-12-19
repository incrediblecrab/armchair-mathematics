```python
from pathlib import Path
import subprocess, shutil

w, = [p.parent for p in Path(".").glob("harborth14_*/nonpositive.u64")]
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
using namespace std;
using U=uint32_t;
using L=uint64_t;
constexpr int ALL=(1<<14)-1;
int rot(int v,int d){return ((v<<d)|(v>>(14-d)))&ALL;}
int mn7[15][15],mn14[15][15],pure7[8][8];
void tables(){
    for(auto& row:mn7) fill_n(row,15,99);
    for(auto& row:mn14) fill_n(row,15,99);
    for(auto& row:pure7) fill_n(row,8,99);
    for(int mask=0;mask<=ALL;++mask){
        int c=__builtin_popcount(mask),d[15]={1};
        for(int y=0;y<14;++y) if(mask>>y&1)
            for(int k=c;k>0;--k) d[k]|=rot(d[k-1],y);
        for(int k=0;k<=c;++k){
            int a=__builtin_popcount(d[k]), b=__builtin_popcount((d[k]|(d[k]>>7))&127);
            mn7[c][k]=min(mn7[c][k],b-1);
            mn14[c][k]=min(mn14[c][k],a-1);
            if(!(mask&0x1555)||!(mask&0x2aaa))
                pure7[c][k]=min(pure7[c][k],b-1);
        }
    }
}
struct Row{int c,y;};
Row row[14];
int n,suffix[15][15],ks[15][15],dense,pure,frozen;
U basis[28];
constexpr U ONE=1u<<28;
bool impose(U eq){
    while(eq&(ONE-1)){
        int j=__builtin_ctz(eq);
        if(!basis[j]){basis[j]=eq; return true;}
        eq^=basis[j];
    }
    return eq==0;
}
int walk(int i,int rem,int target,int a,int b,int p,int part,U form){
    if(!(suffix[i][rem]>>target&1)) return 0;
    if(i==n){
        // a,b exclude stabilizer indices 7,14 by Kneser.
        // Alternatively p>=6 already supplies a whole horizontal parity coset.
        if(!((a>=6 && b>=13)||p>=6)) return 0;
        // A proper sumset must be a parity coset. Thus ALL partial rows
        // are parity-pure (exchange two of their points) and its bit is 1.
        if(part&dense) return 1;
        int fresh=part&~pure;
        pure|=part;
        while(fresh){
            int j=__builtin_ctz(fresh); fresh&=fresh-1;
            if(!impose((1u<<(14+j))|((row[j].c%2)<<j))) return 2;
        }
        return impose(form|ONE)?0:2;
    }
    int c=row[i].c, y=row[i].y;
    bool fixed=frozen>>i&1;
    for(int t=0;t<=c;++t){
        int k=ks[c][t];
        if(k>rem) continue;
        int v=(target+196-k*y)%14;
        if(!(suffix[i+1][rem-k]>>v&1)) continue;
        bool partial=k>0 && k<c;
        U f=form;
        if(k==c) f|=1u<<(14+i);
        else if(k&1) f|=1u<<i;
        int pa=fixed?pure7[c][k]:0;
        int ans=walk(i+1,rem-k,v,a+(fixed?pa:mn7[c][k]),
                     b+(fixed?pa:mn14[c][k]),p+pa,part|(partial<<i),f);
        if(ans) return ans;
    }
    return 0;
}
int solve(L code){
    n=0;
    for(int y=0;y<14;++y){
        int c=(code>>(4*(y%7+7*(y%2))))&15;
        if(c) row[n++]={c,y};
    }
    sort(row,row+n,[](Row a,Row b){return a.c!=b.c?a.c>b.c:a.y<b.y;});
    fill_n(suffix[n],15,0); suffix[n][0]=1;
    dense=pure=0;
    fill_n(basis,28,0);
    for(int i=n-1;i>=0;--i){
        int c=row[i].c,y=row[i].y;
        if(c>7) dense|=1<<i;
        if(c==1){ pure|=1<<i; impose((1u<<i)|(1u<<(14+i))); }
        for(int j=0;j<=14;++j){
            int v=0;
            for(int k=0;k<=min(j,c);++k) v|=rot(suffix[i+1][j-k],k*y%14);
            suffix[i][j]=v;
        }
    }
    do {
        frozen=pure;
        int ans=walk(0,14,0,0,0,0,0,0);
        if(ans) return ans;
    } while(frozen!=pure);
    return 0;
}
int main(int argc,char**argv){
    tables();
    for(int c=1;c<=14;++c){
        for(int k=0;k<=c;++k) ks[c][k]=k;
        stable_sort(ks[c],ks[c]+c+1,[c](int a,int b){return abs(c-2*a)<abs(c-2*b);});
    }
    ifstream in(argv[1],ios::binary); ofstream out(argv[2],ios::binary);
    L code,counts[15][3]={},total=0;
    while(in.read((char*)&code,8)){
        int r=solve(code);
        ++counts[row[0].c][r];
        if(!r) out.write((char*)&code,8);
        ++total;
    }
    out.close(); assert(in.eof()&&out&&total==1295791);
    cout<<"largest exact row : survive, impossible partial dense row, inconsistent F2 equations\n";
    for(int c=5;c<=14;++c) cout<<c<<": "<<counts[c][0]<<" "<<counts[c][1]<<" "<<counts[c][2]<<"\n";
}
'''
(w/"row_filter.cpp").write_text(src)
exe=w/"row_filter"
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","-march=native",str(w/"row_filter.cpp"),"-o",str(exe)],check=True)
out=w/"row_survivors.u64"
subprocess.run([str(exe),str(w/"nonpositive.u64"),str(out)],check=True)
import struct
from collections import Counter
surv=[z for z, in struct.iter_unpack("=Q",out.read_bytes())]
def heights(z): return tuple(z>>(4*(y%7+7*(y%2)))&15 for y in range(14))
print("Remaining exact height orbits:",len(surv))
print("Remaining by number of occupied exact heights:",sorted(Counter(sum(bool(c) for c in heights(z)) for z in surv).items()))
for z in surv[:8]: print(heights(z))
```
