```python
import shutil
import subprocess
import tempfile
from pathlib import Path
from math import comb

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using Wide = unsigned __int128;

struct Half { int len, key, neg; U profile; };
Half half(int digits, int start) {
    int len=0, sums[5]={};
    U profile=0;
    for(int h=0; h<6; ++h, digits>>=3) {
        int i=start+h/2, z=digits&7;
        len+=z;
        profile |= U(z)<<(4*(2*start+h));
        for(int j=0; j<5; ++j) {
            bool bit=(i==j || (i==5 && j<2));
            if(bit!=bool(h%2)) sums[j]+=z;
        }
    }
    int key=0, neg=0;
    for(int j=0; j<5; ++j) {
        key |= (sums[j]%8)<<(3*j);
        neg |= ((8-sums[j]%8)%8)<<(3*j);
    }
    return {len,key,neg,profile};
}

vector<U> profiles, active;
constexpr U guard=0x888888888888ULL;
bool fits(U cap, U w) {
    // Each guarded digit is at least 8, so no subtraction borrows.
    return (((cap|guard)-w)&guard)==guard;
}
bool has_witness(U cap) {
    for(U w:active) if(fits(cap,w)) return true;
    for(U w:profiles) if(fits(cap,w)) {
        active.push_back(w);
        return true;
    }
    return false;
}
int c[12];
long long labelled, bad, classes, badclasses;
void enumerate_caps(int i, int deficit, U cap) {
    if(i==12) {
        if(deficit) return;
        auto pairval=[](int j){return 8*c[2*j]+c[2*j+1];};
        int mult=pairval(0)==pairval(1)?1:2;
        int a=pairval(2), b=pairval(3), d=pairval(4);
        mult*=a==d?1:(a==b||b==d?3:6);
        labelled+=mult;
        ++classes;
        bool ok=has_witness(cap), missing=false;
        for(int j:{2,3,4,5}) if(c[2*j]+c[2*j+1]==0) missing=true;
        if(!ok) {bad+=mult; ++badclasses;}
        if(ok==missing) throw logic_error("exception classification failed");
        return;
    }
    for(int z=max(0,deficit-7*(11-i)); z<=min(7,deficit); ++z) {
        c[i]=7-z;
        if((i==3||i==7||i==9) && 8*c[i-3]+c[i-2]>8*c[i-1]+c[i]) continue;
        enumerate_caps(i+1,deficit-z,cap|(U(c[i])<<(4*i)));
    }
}
string decimal(Wide x) {
    string s;
    do {s.push_back(char('0'+x%10)); x/=10;} while(x);
    reverse(s.begin(),s.end());
    return s;
}
int main() {
    {
        vector<vector<U>> right(41*32768);
        for(int x=0; x<(1<<18); ++x) {
            Half h=half(x,3);
            if(h.len<=40) right[32768*h.len+h.key].push_back(h.profile);
        }
        for(int x=0; x<(1<<18); ++x) {
            Half h=half(x,0);
            if(h.len<=40)
                for(U w:right[32768*(40-h.len)+h.neg]) profiles.push_back(w|h.profile);
        }
    }
    auto energy=[](U x){int e=0;for(;x;x>>=4)e+=int(x&15)*int(x&15);return e;};
    sort(profiles.begin(),profiles.end(),[&](U x,U y){
        int a=energy(x), b=energy(y); return a!=b?a<b:x<y;
    });
    cout<<"distinct length-40 zero-sum multiplicity profiles: "<<profiles.size()<<endl;
    for(int layer:{71,70,69}) {
        labelled=bad=classes=badclasses=0;
        enumerate_caps(0,84-layer,0);
        cout<<"layer="<<layer<<" labelled="<<labelled<<" without_witness="<<bad
            <<" permutation_classes="<<classes<<" bad_classes="<<badclasses<<endl;
    }

    int choose[8][8]={};
    for(int n=0;n<8;++n) {
        choose[n][0]=choose[n][n]=1;
        for(int k=1;k<n;++k) choose[n][k]=choose[n-1][k-1]+choose[n-1][k];
    }
    for(int a=0;a<=2;++a) {
        fill(c,c+10,7); c[10]=a; c[11]=5-a;
        U cap=0;
        for(int i=0;i<12;++i) cap|=U(c[i])<<(4*i);
        Wide indexed=0;
        int distinct=0;
        for(U w:profiles) if(fits(cap,w)) {
            ++distinct;
            Wide weight=1;
            for(int i=0;i<12;++i) weight*=choose[c[i]][(w>>(4*i))&15];
            indexed+=weight;
        }
        cout<<"first five pairs full, sixth=("<<a<<","<<5-a<<"): "
            <<distinct<<" profiles, indexed N_40="<<decimal(indexed)<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "check.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(p / "check.cpp"), "-o", str(p / "check")], check=True)
    subprocess.run([str(p / "check")], check=True, timeout=250)
print("independent labelled totals, layers 71,70,69:",
      [comb(84-l+11,11)-12*comb(84-l-8+11,11) for l in (71,70,69)])
```
