```python
from pathlib import Path
import shutil, subprocess

w = Path("/tmp/egz27_cmup3edf")
assert (w / "reps.txt").is_file()
header = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using B=uint8_t;
using U=unsigned __int128;
using V=array<int,5>;
constexpr int pw[]={1,3,9,27,81};
B dg[243][5],wt[243],plus3[243][243],neg3[243],ws[243][243],pred[243],stepj[243];
void init(){
    for(int x=0;x<243;x++)for(int j=0;j<5;j++){
        int d=x/pw[j]%3;
        dg[x][j]=d;wt[x]+=d;neg3[x]+=((3-d)%3)*pw[j];
        if(d){pred[x]=x-pw[j];stepj[x]=j;}
    }
    for(int x=0;x<243;x++)for(int y=0;y<243;y++){
        int z=0;for(int j=0;j<5;j++)z+=(dg[x][j]+dg[y][j])%3*pw[j];
        plus3[x][y]=z;ws[x][y]=wt[z];
    }
}
string dec(U x){if(!x)return "0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
struct Test {
    V f;
    B n[243]={};
    uint32_t mask[243];
    explicit Test(V cols):f(cols){
        for(int v=1;v<243;v++)
            n[v]=plus3[n[pred[v]]][neg3[f[stepj[v]]]];
        for(int b=0;b<243;b++){
            uint32_t m=0;
            for(int v=0;v<243;v++)m|=1u<<(wt[v]+ws[b][n[v]]);
            mask[b]=m;
        }
    }
    // A mod-9 lift is F=f+3A. For this u, test using only z=A u mod 3.
    struct Filter{int carry;uint32_t targets;};
    Filter filter(int u) const {
        int carry=0,lo=wt[u]+wt[n[u]];
        for(int i=0;i<5;i++){
            int s=0;for(int j=0;j<5;j++)s+=dg[f[j]][i]*dg[u][j];
            carry+=((45-s)%9/3)*pw[i];
        }
        uint32_t targets=0;
        for(int L:{44,45})if(L>=lo&&(L-lo)%3==0&&(L-lo)/3<=20)
            targets|=1u<<((L-lo)/3);
        return {carry,targets};
    }
    bool hit(Filter h,int z) const {
        return mask[plus3[h.carry][neg3[z]]]&h.targets;
    }
    vector<int> misses(int u) const {
        int u2=neg3[u];
        auto h=filter(u),g=filter(u2);
        vector<int> r;
        for(int z=0;z<243;z++)if(!hit(h,z)&&!hit(g,neg3[z]))r.push_back(z);
        return r;
    }
};
'''
(w / "lift.hpp").write_text(header)
src = r'''
#include "lift.hpp"
int main(int argc,char**argv){
    init();ifstream in(argv[1]);ofstream out(argv[2]);assert(in&&out);
    V f;int mult,h14;
    uint64_t orbits=0,ordered=0,sorbs=0,sordered=0,closed[5]={},maxprod=0;
    U left=0;map<int,uint64_t> minhist;map<int,uint64_t> phist;
    while(in>>f[0]>>f[1]>>f[2]>>f[3]>>f[4]>>mult>>h14){
        orbits++;ordered+=mult;Test t(f);
        uint64_t product=1;int smallest=244;
        for(int j=0;j<5;j++){
            auto m=t.misses(pw[j]);
            if(m.empty()){closed[j]++;product=0;break;}
            product*=m.size();smallest=min(smallest,int(m.size()));
        }
        if(!product)continue;
        sorbs++;sordered+=mult;left+=U(product)*mult;maxprod=max(product,maxprod);
        minhist[smallest]++;int k=0;for(uint64_t a=product;a>=10;a/=10)k++;phist[k]++;
        for(int x:f)out<<x<<' ';
        out<<mult<<' '<<h14<<' '<<product<<'\n';
    }
    assert(orbits==264920&&ordered==3717148320ULL);
    cout<<"One-column exclusion, first universally successful column (1..5):";
    for(auto c:closed)cout<<' '<<c;
    cout<<"\nSurviving reduction orbits / ordered reductions: "<<sorbs<<" / "<<sordered
        <<"\nOrdered lifts missing every one-column trial: "<<dec(left)
        <<"\nOf total lifts over no-15 reductions: "<<dec(U(ordered)*847288609443ULL)
        <<"\nLargest remaining lift product per representative: "<<maxprod
        <<"\nSurvivor histogram by floor(log10(product)):";
    for(auto [k,v]:phist)cout<<' '<<k<<':'<<v;
    cout<<"\nSurvivor histogram by smallest column domain:";
    for(auto [k,v]:minhist)cout<<' '<<k<<':'<<v;
    cout<<'\n';
}
'''
(w / "single.cpp").write_text(src)
cc = shutil.which("c++") or shutil.which("g++")
subprocess.run([cc, "-O3", "-std=c++17", str(w/"single.cpp"), "-o", str(w/"single")], check=True)
subprocess.run([str(w/"single"), str(w/"reps.txt"), str(w/"survivors1.txt")], check=True, timeout=282)
```
