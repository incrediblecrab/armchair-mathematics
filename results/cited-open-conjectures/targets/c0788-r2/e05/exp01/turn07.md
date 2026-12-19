```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Exhaust the last refinement without a quadratic relaxation. The only
# double cell is (height 0, horizontal residue 0). Name its two slots.
# The action z -> u*z + a*y + b on horizontal residues z mod 3 pins
# those slots to 0,1 and the slot (height 8, residue 0) to 0.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using U=uint64_t;
struct Slot { int y,r; };
array<Slot,25> p;
constexpr U rep=0x0001000100010001ULL, valid=4095*rep;
U shift(U v,int y,int r) {
    U low=((U(1)<<y)-1)*rep;
    v=((v<<y)&(valid^low))|((v>>(12-y))&low);
    return r?((v<<(16*r))|(v>>(64-16*r))):v;
}
int neg(int a,int d){return (d-a)%d;}

U suffix[26][13]{},need[26][13]{},power3[23]{};
U cert[26]{},nodes[26]{},covered=0,checked=0,zeros=0;
int z[25]{},firstzero[25]{};

int coefficient(int length,int modulus) {
    int a[13][12][12]{}; a[0][0][0]=1;
    for(int i=0;i<length;i++){
        int x=p[i].r;
        while(x%3!=z[i])x+=4;
        for(int k=12;k>0;k--)for(int y=0;y<12;y++)for(int h=0;h<modulus;h++)
            a[k][(y+p[i].y)%12][(h+x)%modulus]+=a[k-1][y][h];
    }
    return a[12][0][0];
}
int mitm(int mod) {
    int d[13][12][12]{},ans=0;
    for(int side=0;side<2;side++){
        int n=side?13:12,off=side?12:0;
        for(int mask=0;mask<(1<<n);mask++){
            int k=__builtin_popcount(unsigned(mask));
            if(k>12)continue;
            int y=0,x=0;
            for(int m=mask;m;m&=m-1){
                int j=off+__builtin_ctz(unsigned(m)),h=p[j].r;
                while(h%3!=z[j])h+=4;
                y+=p[j].y;x+=h;
            }
            x%=mod;y%=12;
            if(side)ans+=d[12-k][neg(y,12)][neg(x,mod)];
            else d[k][y][x]++;
        }
    }
    return ans;
}

struct DP{U b[13][3]{};};
void dfs(int i,const DP& d) {
    nodes[i]++;
    bool forced=d.b[12][0]&1;
    for(int k=0;!forced&&k<=min(i,12);k++){
        // Prefix choices with the SAME (count,height,x mod 4) and all
        // three x mod 3 sums cancel any realization of a matching suffix.
        forced=(d.b[k][0]&d.b[k][1]&d.b[k][2]&need[i][k])!=0;
    }
    if(forced){
        cert[i]++;
        covered+=power3[25-max(3,i)];
        return;
    }
    if(i==25){
        int n=coefficient(25,12);
        assert(n==mitm(12));
        checked++;covered++;
        if(!n){if(!zeros)copy(z,z+25,firstzero);zeros++;}
        return;
    }
    DP add;
    for(int k=1;k<=min(12,i+1);k++)for(int t=0;t<3;t++)
        add.b[k][t]=shift(d.b[k-1][t],p[i].y,p[i].r);
    int start=i==1?1:0, end=i<3?start+1:3;
    for(z[i]=start;z[i]<end;z[i]++){
        DP e=d;
        for(int k=1;k<=min(12,i+1);k++)for(int t=0;t<3;t++)
            e.b[k][(t+z[i])%3]|=add.b[k][t];
        dfs(i+1,e);
    }
}
int main(){
    p[0]={0,0};p[1]={0,0};p[2]={8,0};
    int j=3;
    for(int y:{0,9,8,5,4,1})for(int r=0;r<4;r++)
        if(r||(!(y==0||y==8)))p[j++]={y,r};
    assert(j==25);
    suffix[25][0]=1;
    for(int i=24;i>=0;i--)for(int k=0;k<=12;k++)
        suffix[i][k]=suffix[i+1][k]|(k?shift(suffix[i+1][k-1],p[i].y,p[i].r):0);
    for(int i=0;i<=25;i++)for(int k=0;k<=12;k++)
        for(int y=0;y<12;y++)for(int r=0;r<4;r++)
            if((suffix[i][12-k]>>(16*neg(r,4)+neg(y,12)))&1)
                need[i][k]|=U(1)<<(16*r+y);
    power3[0]=1;for(int i=1;i<=22;i++)power3[i]=3*power3[i-1];
    // Rebuild turn 6's displayed lift of this refinement.
    for(int i=0;i<25;i++){
        auto [y,r]=p[i];z[i]=(y*y+r*r+y*r+(i==1))%3;
    }
    int P=coefficient(25,4),N=coefficient(25,12);
    assert(P==mitm(4)&&N==mitm(12));
    cout<<"Final refinement: projected-zero subsets "<<P
        <<"; sample exact coefficient "<<N<<endl;
    // Every projected-zero 12-subset uses a free slot, so exactly one
    // third of all normalized assignments give it horizontal sum 0 mod 3.
    cout<<"Exact sum of coefficients over normalized assignments: "<<P*power3[21]<<endl;
    DP d;d.b[0][0]=1;dfs(0,d);
    assert(covered==power3[22]);
    cout<<"Depth / prefixes visited / prefixes with a forced zero:\n";
    for(int i=0;i<=25;i++)if(nodes[i])cout<<i<<" "<<nodes[i]<<" "<<cert[i]<<"\n";
    cout<<"Normalized assignments covered "<<covered<<", unresolved full leaves evaluated "
        <<checked<<", zero coefficients "<<zeros<<endl;
    if(zeros){
        cout<<"Candidate:";
        array<bool,144> used{};
        for(int i=0;i<25;i++){
            int x=p[i].r;while(x%3!=firstzero[i])x+=4;
            int id=x+12*p[i].y;assert(!used[id]);used[id]=true;
            cout<<" ("<<x<<","<<p[i].y<<")";
        }
        cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as folder:
    w = Path(folder)
    (w/"last.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc,"-std=c++17","-O3","last.cpp","-o","last"],cwd=w,check=True)
    subprocess.run(["./last"],cwd=w,check=True)
```
