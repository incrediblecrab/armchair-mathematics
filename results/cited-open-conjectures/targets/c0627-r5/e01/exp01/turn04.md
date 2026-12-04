```python
# Independent check of the finite reduction: match two halves by their actual
# length and five coordinate sums, without using the carry or interval formulas.
import shutil, subprocess, tempfile
from pathlib import Path
from math import comb

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
struct Half {int len, key, neg; U w;};
Half half(int bits,int start){
    int len=0,s[5]={}; U w=0;
    for(int h=0;h<6;h++,bits>>=3){
        int i=start+h/2, z=bits&7;
        len+=z; w|=U(z)<<(4*(2*start+h));
        for(int j=0;j<5;j++) {
            bool bit=(i==j || (i==5 && j<2));
            if(bit!=bool(h%2)) s[j]+=z;
        }
    }
    int k=0,n=0;
    for(int j=0;j<5;j++){ k|=(s[j]%8)<<(3*j); n|=((8-s[j]%8)%8)<<(3*j); }
    return {len,k,n,w};
}
vector<U> ws,active;
constexpr U guard=0x888888888888ULL;
bool fits(U c,U w){return (((c|guard)-w)&guard)==guard;}
int c[12],layer;
long long countall,countbad,classes,badclasses;
bool verify(U cap){
    for(U w:active) if(fits(cap,w))return true;
    for(U w:ws) if(fits(cap,w)){active.push_back(w);return true;}
    return false;
}
void rec(int i,int rem,U cap){
    if(i==12){
        if(rem)return;
        auto pairval=[](int j){return 8*c[2*j]+c[2*j+1];};
        int mult=(pairval(0)==pairval(1)?1:2);
        int a=pairval(2),b=pairval(3),d=pairval(4);
        mult*=a==d?1:(a==b||b==d?3:6);
        countall+=mult; classes++;
        bool ok=verify(cap), missing=false;
        for(int j:{2,3,4,5}) if(c[2*j]+c[2*j+1]==0)missing=true;
        if(!ok){countbad+=mult;badclasses++;}
        if(ok==missing) throw logic_error("not the predicted classification");
        return;
    }
    for(int z=max(0,rem-7*(11-i));z<=min(7,rem);z++){
        c[i]=7-z;
        if((i==3||i==7||i==9) &&
           8*c[i-3]+c[i-2]>8*c[i-1]+c[i])continue;
        rec(i+1,rem-z,cap|(U(c[i])<<(4*i)));
    }
}
int main(){
    vector<vector<U>> right(41*32768);
    for(int x=0;x<(1<<18);x++){
        Half h=half(x,3);
        if(h.len<=40)right[32768*h.len+h.key].push_back(h.w);
    }
    for(int x=0;x<(1<<18);x++){
        Half h=half(x,0);
        if(h.len<=40)
            for(U w:right[32768*(40-h.len)+h.neg])ws.push_back(w|h.w);
    }
    // Try balanced witnesses first; ordering is irrelevant to completeness.
    auto energy=[](U x){int e=0;for(;x;x>>=4)e+=int(x&15)*int(x&15);return e;};
    sort(ws.begin(),ws.end(),[&](U x,U y){
        int a=energy(x),b=energy(y);return a!=b?a<b:x<y;
    });
    cout<<"distinct zero-sum multiplicity profiles in [0,7]^12: "<<ws.size()<<endl;
    for(layer=71;layer>=69;layer--){
        countall=countbad=classes=badclasses=0;
        rec(0,84-layer,0);
        cout<<layer<<" labelled="<<countall<<" without witness="<<countbad
            <<" permutation classes="<<classes<<" bad classes="<<badclasses<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"independent.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(p/"independent.cpp"),"-o",str(p/"independent")],check=True)
    subprocess.run([str(p/"independent")],check=True,timeout=245)
print("independent labelled layer sizes:", [
    comb(84-l+11,11)-12*comb(84-l-8+11,11) for l in (71,70,69)])
```
