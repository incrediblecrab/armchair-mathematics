```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations_with_replacement
from collections import Counter
from math import isqrt
import subprocess, time

def mink(g):
    z = 1
    for p in range(2, 2*g+2):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        d = p-1
        while d <= 2*g:
            z *= p**(2*g//d)
            d *= p
    return z

T = [mink(g) for g in range(52)]
def vp(n):
    assert n > 0
    k = 0
    while n % 5 == 0:
        n //= 5
        k += 1
    return k

t = vp(T[51])
inv = pow(T[51]//5**t, -1, 125)
def sig(x):
    if not x:
        return None, 0
    v = vp(x)
    return t-v, (x//5**v)*inv % 125

src = r'''
#include <boost/multiprecision/cpp_int.hpp>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using Z=boost::multiprecision::cpp_int;
using K=uint32_t;
struct Part { K a,b; int w,k; };
struct Family {
    int w=0,r=0;
    vector<Z> e;
    vector<Part> parts;
};
unordered_map<K,Family> fam;
Z T[52], R[52][52], C[151][151], stepT[52];
long long states=0;

Family& family(K A) {
    auto [it,fresh]=fam.try_emplace(A);
    auto& f=it->second;
    if (!fresh) return f;
    int ds[3];
    for (K x=A;x;x>>=8) {
        assert(f.r<3);
        ds[f.r++]=x&255;
        f.w+=int(x&255)-1;
    }
    assert(f.w<=149);
    f.e.resize(150-f.w);
    for (int mask=0;mask<(1<<f.r);mask+=(f.r?2:1)) {
        K a=0,b=0;
        int w=0;
        for (int j=f.r-1;j>=0;--j) {
            if ((mask>>j)&1) { a=(a<<8)|ds[j]; w+=ds[j]-1; }
            else b=(b<<8)|ds[j];
        }
        int mult=f.r?2:1;
        bool found=false;
        for (auto& p:f.parts) if (p.a==a && p.b==b) {
            p.k+=mult; found=true; break;
        }
        if (!found) f.parts.push_back({a,b,w,mult});
    }
    return f;
}

const Z& E(int q,int m,K A);

Z split(int q,int g,int m,K A) {
    Z s=0;
    for (const auto& p:family(A).parts) {
        Z v=0;
        for (int i=((q-p.w)%3+3)%3;i<=m;i+=3) {
            int h=(i+p.w+3-q)/3;
            assert(h>=1 && h<g);
            v+=C[m][i]*R[g][h]*E(q,i,p.a)*E(q,m-i,p.b);
        }
        s+=p.k*v;
    }
    return s;
}

Z strings(int q,int g,int m,K A) {
    int r=family(A).r,n=q+m+r;
    if (!g) {
        assert((q==3 && !m && !A) || (q==4 && m==1 && !A));
        return 1;
    }
    Z s=0;
    if (m) s=m*(2*g+n-4)*E(q-1,m-1,A);
    for (int j=0;j<r;) {
        int d=(A>>(8*j))&255, k=1;
        while (j+k<r && int((A>>(8*(j+k)))&255)==d) ++k;
        if (d==3) {
            assert(j==0);
            s+=k*E(q-1,m+1,A>>8);
        } else s+=k*E(q-1,m,A-(K(1)<<(8*j)));
        j+=k;
    }
    return s;
}

// E = T_{2g} <tau_0^q tau_2^m prod_A tau_d>.
// Dimension fixes q uniquely in {1,2,3} at fixed (m,A).
const Z& E(int q,int m,K A) {
    auto& f=family(A);
    int w=m+f.w;
    assert(q>=1 && q<=3 && m>=0 && w<=149 && (w+3-q)%3==0);
    Z& x=f.e[m];
    if (x!=0) return x;
    ++states;
    int g=(w+3-q)/3;
    if (q>1) x=strings(q,g,m,A);
    else {
        Z num=stepT[g]*strings(4,g-1,m,A)+6*split(2,g,m,A);
        int den=12*(2*g-1+m+f.r);
        assert(num%den==0);
        x=num/den;
    }
    assert(x>0);
    return x;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    for (auto& z:T) cin>>z;
    for (int g=0;g<=51;g++) {
        if (g) stepT[g]=T[g]/T[g-1];
        for (int h=0;h<=g;h++) R[g][h]=T[g]/(T[h]*T[g-h]);
    }
    for (int m=0;m<=150;m++) {
        C[m][0]=C[m][m]=1;
        for (int i=1;i<m;i++) C[m][i]=C[m-1][i-1]+C[m-1][i];
    }
    Z oneDen=1;
    for (int g=1;g<=50;g++) {
        oneDen*=24*g;
        assert(E(1,g==1?1:0,g==1?0:3*g-1)*oneDen==T[g]);
    }
    int m,r;
    while (cin>>m>>r) {
        K A=0;
        for (int j=0,d;j<r;j++) { cin>>d; A|=K(d)<<(8*j); }
        Z H=stepT[51]*E(2,m,A), S=split(1,51,m,A);
        cout<<H<<" "<<S<<"\n";
    }
    cerr<<"Exact cached states: "<<states<<"\n";
}
'''
good = [d for d in range(3,151) if d%5 in (1,2)]
cases = []
for r in range(4):
    for A in combinations_with_replacement(good,r):
        m = 149-sum(d-1 for d in A)
        if m>=0:
            cases.append((m,A))
assert Counter(len(A) for m,A in cases)=={0:1,1:58,2:826,3:5270}
control = (25,(125,))
inp = " ".join(map(str,T))+"\n"+"".join(
    " ".join(map(str,(m,len(A),*A)))+"\n" for m,A in [control,*cases])
with TemporaryDirectory(prefix="psi51_") as tmp:
    path=Path(tmp)/"search.cpp"
    path.write_text(src)
    exe=path.with_suffix("")
    subprocess.run(["g++","-std=c++17","-O2",str(path),"-o",str(exe)],check=True)
    start=time.monotonic()
    out=subprocess.run([str(exe)],input=inp,text=True,stdout=subprocess.PIPE,check=True)
    print("seconds",round(time.monotonic()-start,1))
rows=out.stdout.splitlines()
assert len(rows)==len(cases)+1
H,S=map(int,rows[0].split())
print("control (25,(125,)): signed exponents and unit residues H,S,H+S",
      sig(H),sig(S),sig(H+S))
assert sig(H)==(25,57)
hist=[Counter() for _ in range(4)]
maxima=[None]*4
edge=Counter()
triggers=[]
for (m,A),row in zip(cases,rows[1:]):
    H,S=map(int,row.split())
    e,u=sig(H+S)
    r=len(A)
    hist[r][max(e,0)]+=1
    if maxima[r] is None or e>maxima[r][0]:
        maxima[r]=(e,m,A,u,sig(H),sig(S))
    eh,es=sig(H)[0],sig(S)[0]
    if max(eh,es if es is not None else -10000)>=24:
        edge[(r,eh,es,e)]+=1
    if e>=25:
        triggers.append((m,A,e,u))
for r in range(4):
    print("r",r,"exponent counts",sorted(hist[r].items()),"max (e,m,A,u,Hsig,Ssig)",maxima[r])
print("near threshold (r,eH,eS,eSum):count",sorted(edge.items(),key=str))
print("triggers",len(triggers),triggers[:25])
```
