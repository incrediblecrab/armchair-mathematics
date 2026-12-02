```python
from pathlib import Path
import sys, subprocess
from collections import Counter

work = Path("/tmp/liu_xu_51_t0kria4k")
sys.path.insert(0, str(work))
import calc as c

src = r'''
#include <boost/multiprecision/cpp_int.hpp>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using Z = boost::multiprecision::cpp_int;
using Key = uint64_t;
struct Part { Key a,b; int weight, mult; };
struct Family {
    int w=0, r=0;
    vector<Z> e;
    vector<Part> parts;
};
unordered_map<Key,Family> fam;
Z T[52], R[52][52], C[151][151];
long long states=0;

Family& family(Key A) {
    auto [it,fresh]=fam.try_emplace(A);
    auto& f=it->second;
    if (!fresh) return f;
    vector<int> d;
    for (Key k=A;k;k>>=8) {
        d.push_back(k&255);
        f.w+=d.back()-1;
    }
    f.r=d.size();
    assert(f.w<=149);
    f.e.resize(150-f.w);
    // Put the first labelled exceptional marking on the right, and use
    // symmetry to recover both orders. Empty A has no such marking.
    for (int mask=0;mask<(1<<f.r);mask+=(f.r?2:1)) {
        Key a=0,b=0;
        int w=0;
        for (int j=f.r-1;j>=0;--j) {
            if (mask>>j&1) { a=(a<<8)|d[j]; w+=d[j]-1; }
            else b=(b<<8)|d[j];
        }
        bool found=false;
        for (auto& p:f.parts) if (p.a==a && p.b==b) {
            p.mult+=2; found=true; break;
        }
        if (!found) f.parts.push_back({a,b,w,f.r?2:1});
    }
    return f;
}
const Z& E(int q,int m,Key A);
Z split(int q,int g,int m,Key A) {
    Z s=0;
    for (const auto& p:family(A).parts) {
        Z v=0;
        for (int i=((q-p.weight)%3+3)%3;i<=m;i+=3) {
            int h=(i+p.weight+3-q)/3;
            assert(h>=1 && h<g);
            v+=C[m][i]*R[g][h]*E(q,i,p.a)*E(q,m-i,p.b);
        }
        s+=p.mult*v;
    }
    return s;
}
Z strings(int q,int g,int m,Key A) {
    int n=q+m+family(A).r;
    if (!g) {
        assert((q==3 && !m && !A) || (q==4 && m==1 && !A));
        return 1;
    }
    Z s=0;
    if (m) s=m*(2*g+n-4)*E(q-1,m-1,A);
    for (int j=0;j<family(A).r;) {
        int d=(A>>(8*j))&255, k=1;
        while (((A>>(8*(j+k)))&255)==unsigned(d)) ++k;
        if (d==3) {
            assert(j==0);
            s+=k*E(q-1,m+1,A>>8);
        } else s+=k*E(q-1,m,A-(Key(1)<<(8*j)));
        j+=k;
    }
    return s;
}
const Z& E(int q,int m,Key A) {
    auto& f=family(A);
    assert(q>=1 && q<=3 && m>=0 && m+f.w<=149);
    int w=m+f.w;
    assert((w+3-q)%3==0);
    // At fixed (m,A) there is exactly one compatible q in {1,2,3}.
    Z& x=f.e[m];
    if (x!=0) return x;
    ++states;
    int g=(w+3-q)/3;
    if (q>1) x=strings(q,g,m,A);
    else {
        Z num=(T[g]/T[g-1])*strings(4,g-1,m,A)+6*split(2,g,m,A);
        int den=12*(2*g-1+m+f.r);
        assert(num%den==0);
        x=num/den;
    }
    assert(x>0);
    return x;
}
int main() {
    for (auto& t:T) cin>>t;
    for (int g=0;g<=51;g++)
        for (int h=0;h<=g;h++) R[g][h]=T[g]/(T[h]*T[g-h]);
    for (int m=0;m<=150;m++) {
        C[m][0]=C[m][m]=1;
        for (int i=1;i<m;i++) C[m][i]=C[m-1][i-1]+C[m-1][i];
    }
    int m,r;
    while (cin>>m>>r) {
        Key A=0;
        for (int j=0,d;j<r;j++) { cin>>d; A|=Key(d)<<(8*j); }
        Z H=R[51][1]*T[1]*E(2,m,A), S=split(1,51,m,A);
        cout<<H<<" "<<S<<"\n";
    }
    cerr<<"exact cached states "<<states<<"\n";
}
'''
(work/"layer.cpp").write_text(src)
exe = str(work/"layer")
subprocess.run(["g++","-std=c++17","-O2",str(work/"layer.cpp"),"-o",exe],check=True)
cases = [(m,A) for r in range(4) for m,A in c.profiles(r)]
inp = " ".join(map(str,c.T))+"\n"+"".join(
    " ".join(map(str,(m,len(A),*A)))+"\n" for m,A in cases)
out = subprocess.run([exe],input=inp,text=True,stdout=subprocess.PIPE,check=True)
rows = out.stdout.splitlines()
assert len(rows)==len(cases)
hist=[Counter() for _ in range(4)]
maxima=[None]*4
triggers=[]
near=Counter()
for (m,A),row in zip(cases,rows):
    H,S=map(int,row.split())
    if len(A)<3 and (not A or m==24):
        assert (H,S)==c.hs(m,A)
    X=H+S
    e=c.exponent(X)
    hist[len(A)][e]+=1
    if maxima[len(A)] is None or e>maxima[len(A)][0]:
        maxima[len(A)]=(e,m,A,c.unit(X))
    if e>=25:
        triggers.append((m,A,e,c.unit(X)))
    if len(A)==3 and e>=24:
        near[(c.exponent(H),c.exponent(S) if S else None,e)]+=1
for r in range(4):
    print("r",r,"counts",sorted(hist[r].items()),"max (e,m,A,unit mod 125)",maxima[r])
print("r=3 near-threshold (eH,eS,eSum)",sorted(near.items(),key=str))
print("triggers",len(triggers),triggers[:20])
```
