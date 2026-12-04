```python
import json, shutil, subprocess, time
from pathlib import Path
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

N = 57
data = json.loads(Path("rudin57_short5_certificates_v1.json").read_text())
four = {tuple(key): [Fraction(*v) for v in ts] for key, _, _, _, ts in data["four"]}
def square(z):
    return z >= 0 and isqrt(z)**2 == z

# Score each finite quartet list BEFORE using it as a forbidden clause.
# For normalized slope n/d at index h, multiply the whole AP by d^2.
banned = []
positive_cases = []
for key, ts in four.items():
    for g in range(1, 57//key[-1]+1):
        for h in range(N-g*key[-1]):
            S = (h, *(h+g*i for i in key))
            high = 0
            for v in ts:
                t = v/g
                n,d = t.numerator,t.denominator
                a,q = d*d-h*n*d,n*d
                hits = tuple(i for i in range(N) if square(a+q*i))
                assert set(S) <= set(hits)
                high = max(high,len(hits))
                positive_cases.append((len(hits),key,g,h,a,q,hits))
            if high < 13:
                banned.append(S)

print("Oriented quartet keys with finite nonempty positive lists:",
      [(k, list(map(str,T))) for k,T in four.items() if T])
print("Finite-slope placements scored:",len(positive_cases),
      "maximum and one exact witness:",max(positive_cases,default=None))
print("Forbidden positioned quartets:",len(banned),flush=True)
Path("r57_quartets.txt").write_text("".join("%d %d %d %d\n"%S for S in banned))

# Normalize the first selected index to 0; DO NOT quotient by reflection.
# Conditional on the supplied Q(54) and 52-window rigidity, the spans
# of 13 and 12 selected positions are at least 54 and 52 respectively.
# The other entries are lower bounds on the span of k selected hits.
# In particular four squares in length five are allowed.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
using namespace std;
using U=uint64_t;
U forbid4[57][57][57], intervalMask[58][58];
const int ord[13]={0,12,1,11,2,10,3,9,4,8,5,7,6};
const int spanMin[14]={0,0,1,2,4,7,12,15,22,26,35,40,52,54};
int pos[13],D;
U counts[14]={},nsol=0;
ofstream out;
void visit(int k,U mask,U banned){
    ++counts[k];
    if(k==13){
        out.write(reinterpret_cast<const char*>(&mask),sizeof(mask));
        ++nsol;
        return;
    }
    const int j=ord[k];
    int lo=0,hi=D;
    if(j==0) hi=0;
    if(j==12) lo=D;
    for(int i=0;i<k;++i){
        int l=ord[i];
        if(l<j) lo=max(lo,pos[i]+spanMin[j-l+1]);
        else hi=min(hi,pos[i]-spanMin[l-j+1]);
    }
    if(lo>hi) return;
    U choices=intervalMask[lo][hi]&~banned;
    while(choices){
        int z=__builtin_ctzll(choices);
        U bit=U(1)<<z;
        choices-=bit;
        U nb=banned;
        if(k<12)
            for(int i=1;i<k;++i)
                for(int l=0;l<i;++l)
                    nb|=forbid4[z][pos[i]][pos[l]];
        pos[k]=z;
        visit(k+1,mask|bit,nb);
    }
}
int main(int argc,char**argv){
    D=atoi(argv[1]);
    ifstream in("r57_quartets.txt");
    array<int,4> v;
    while(in>>v[0]>>v[1]>>v[2]>>v[3]){
        do { forbid4[v[0]][v[1]][v[2]]|=U(1)<<v[3]; }
        while(next_permutation(v.begin(),v.end()));
    }
    for(int i=0;i<57;++i) for(int j=i;j<57;++j)
        intervalMask[i][j]=((U(1)<<(j-i+1))-1)<<i;
    out.open(argv[2],ios::binary);
    visit(0,0,0);
    out.close();
    if(!out) return 2;
    cout<<"span "<<D<<": "<<nsol<<" translation representatives; "
        <<(57-D)*nsol<<" positioned masks; nodes by depth:";
    for(auto x:counts) cout<<" "<<x;
    cout<<endl;
}
'''
Path("r57_masks.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert cc, "no C++ compiler for the exact bitset enumerator"
subprocess.run([cc,"-std=c++17","-O3","r57_masks.cpp","-o","r57_masks"],check=True)
start=time.monotonic()
for D in (54,55,56):
    path=f"r57_qsieve_{D}.u64"
    result=subprocess.run(["./r57_masks",str(D),path],check=True,capture_output=True,text=True,
                          timeout=max(1,275-(time.monotonic()-start)))
    print(result.stdout.strip(),flush=True)
    assert Path(path).stat().st_size%8==0
print("Stored oriented translation representatives; elapsed seconds:",round(time.monotonic()-start,2))
```
