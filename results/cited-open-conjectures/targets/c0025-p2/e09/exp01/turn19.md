```python
from fractions import Fraction
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np
from sympy import divisors, factorint, mobius, totient

# Rows are the simple Co3 Galois-packet sums from turn 18. A rational
# multiplicity-free character selects whole rows, each at most once.
G = 495766656000
T = [[1]*38] + [list(map(int,line.split())) for line in """
23 -1 7 -1 5 -4 3 -5 3 -2 -1 -1 1 -2 4 2 1 -3 1 2 -1 -1 2 1 1 0 -2 0 0 1 1 0 -1 -1 0 -2 0 -1
253 -11 13 1 10 10 1 9 3 3 1 -2 -2 4 10 1 -1 3 -1 1 1 -1 3 0 0 -2 0 -1 0 0 1 -1 1 0 0 2 0 0
253 -11 29 1 10 10 5 -11 3 3 1 -2 2 2 2 1 1 -3 -3 1 1 -1 -1 0 -2 2 -2 1 0 0 -1 -1 1 0 0 0 0 2
275 11 35 -1 14 5 7 15 5 0 -1 2 2 -1 5 2 1 5 1 2 -1 1 0 0 0 1 3 0 -1 0 -1 0 -1 0 -1 1 -1 0
1771 11 -21 7 16 -11 -5 -5 1 -4 -1 2 0 -3 21 0 -1 -1 -1 -2 -2 1 4 0 -2 1 1 0 1 -1 0 0 0 0 0 -1 -1 1
1792 32 0 -14 -8 64 0 0 2 -8 2 -4 0 0 0 0 0 0 0 -2 4 2 0 -1 0 0 0 0 2 4 0 0 0 -1 -2 0 0 0
2024 0 104 8 26 -1 8 -24 4 -1 0 0 2 5 -1 1 0 -4 4 -1 -1 0 -1 0 0 -1 -3 -1 1 -1 -1 1 1 0 0 1 -1 -1
4025 1 105 -7 29 -25 5 -35 5 0 1 1 -3 -3 15 0 -1 -5 -1 2 2 1 0 -1 1 -1 1 0 -1 0 0 0 0 1 0 -1 1 0
5544 0 168 0 36 -45 8 40 4 -6 0 0 0 -3 3 0 0 4 -4 0 0 0 -2 0 -2 -1 1 0 1 0 0 0 0 0 1 -1 1 -2
7040 0 -128 -16 20 -88 0 0 0 -10 0 0 4 16 -8 -2 0 0 0 2 2 0 2 0 0 0 0 -2 0 2 -2 0 -2 0 2 0 0 2
7084 44 -84 -14 19 10 -4 -4 -1 9 2 -1 3 6 18 0 0 0 0 -2 4 -1 1 0 -1 2 2 0 -1 0 0 1 0 0 0 0 0 -2
8855 55 231 -7 35 -1 11 19 0 5 1 1 3 -3 -9 0 1 1 5 -4 2 0 1 0 1 -1 1 0 0 -1 0 -1 0 0 0 -1 1 1
19250 -110 210 14 -10 80 -6 10 0 0 -2 -2 6 12 0 0 -2 -2 6 2 -4 0 0 0 -2 0 4 0 0 0 0 0 0 0 -1 0 4 0
23000 120 280 8 5 50 8 40 0 0 0 3 1 10 10 -2 0 0 0 2 -1 0 0 -1 1 2 -2 0 0 0 1 0 1 -1 0 0 0 0
26082 -54 -126 0 0 81 10 -6 -3 7 0 0 0 9 9 0 -2 2 2 0 0 1 -1 1 0 1 -3 0 0 1 0 -1 0 1 0 -1 -1 -1
31625 -55 -55 -1 35 35 -7 25 0 0 -1 -1 -1 -1 35 -1 1 1 1 -1 -1 0 0 0 1 -1 -5 1 0 0 -1 0 -1 0 0 1 1 0
31625 -55 265 -1 35 35 9 -55 0 0 -1 -1 -5 -5 -5 -1 1 1 1 -1 -1 0 0 0 -1 3 -1 -1 0 0 1 0 -1 0 0 1 1 0
31625 -55 505 -1 35 35 5 -35 0 0 -1 -1 7 1 -5 -1 -1 -1 -5 -1 -1 0 0 0 1 -1 1 1 0 0 1 0 -1 0 0 1 -1 0
31878 -66 294 0 45 45 -2 46 3 3 0 -3 -3 -3 -3 0 -2 2 2 0 0 -1 -1 0 1 1 1 0 0 0 0 1 0 0 0 -1 -1 2
40250 10 -70 14 -25 -115 10 10 0 0 -2 1 -1 -7 5 0 -2 -2 -2 -1 5 0 0 1 1 1 1 0 0 0 -1 0 0 -1 0 1 1 0
41216 -32 0 14 -40 -256 0 0 6 16 -2 4 0 0 0 0 0 0 0 -4 -4 -2 0 -1 0 0 0 0 0 4 0 0 0 1 0 0 0 0
57960 120 168 0 45 126 -8 -40 0 10 0 3 -3 6 6 0 0 0 0 0 0 0 -2 1 -1 -2 2 0 0 1 0 0 0 -1 0 0 0 1
63250 -110 210 22 -20 -65 2 -30 0 0 -2 -2 0 3 15 -2 2 2 2 1 4 0 0 0 0 -1 3 0 0 0 0 0 1 0 0 -1 -1 0
73600 144 0 13 16 160 0 0 -5 0 -3 0 0 0 0 2 0 0 0 1 4 -1 0 -1 0 0 0 0 1 0 0 0 -1 1 0 0 0 0
80960 0 -448 8 50 176 0 0 0 10 0 0 2 -16 -16 -2 0 0 0 2 -1 0 2 0 0 0 0 0 0 0 0 0 0 0 1 0 0 -1
91125 45 405 27 0 0 -3 45 0 0 3 0 0 0 0 -1 1 -3 -3 0 0 0 0 1 0 0 0 -1 0 0 0 0 -1 1 -1 0 0 0
93312 -144 0 27 0 0 0 0 -3 12 3 0 0 0 0 2 0 0 0 0 0 1 0 -1 0 0 0 0 0 0 0 0 -1 -1 1 0 0 0
129536 0 -512 8 44 -64 0 0 -4 -14 0 0 4 -8 16 1 0 0 0 -1 -1 0 -2 0 0 0 0 -1 -1 1 1 0 1 0 0 0 0 1
129536 0 512 8 44 -64 0 0 -4 -14 0 0 -4 8 -16 1 0 0 0 -1 -1 0 2 0 0 0 0 1 -1 1 -1 0 1 0 0 0 0 -1
177100 44 140 -14 -29 -20 12 -20 -5 0 2 -1 -1 -4 20 0 0 0 0 1 -5 -1 0 0 1 0 4 0 1 0 -1 0 0 0 0 0 0 0
184437 -99 405 -27 0 0 -3 45 -3 12 -3 0 0 0 0 1 1 -3 -3 0 0 1 0 0 0 0 0 -1 0 0 0 0 1 0 0 0 0 0
221375 55 735 -7 -25 -160 -9 -25 0 0 1 1 3 -12 0 0 -1 3 3 2 2 0 0 0 -1 0 -4 0 0 0 0 0 0 0 0 0 0 0
226688 -176 0 -7 -40 320 0 0 3 -12 1 4 0 0 0 0 0 0 0 -1 2 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
246400 176 0 7 -56 160 0 0 5 0 -1 -4 0 0 0 0 0 0 0 -2 -2 1 0 0 0 0 0 0 -1 0 0 0 0 0 1 0 0 0
249480 0 -504 0 0 -81 8 -24 0 5 0 0 0 9 -9 0 0 4 -4 0 0 0 1 0 0 -1 -3 0 0 -1 0 1 0 0 -1 -1 1 1
253000 0 -440 -8 10 -125 8 40 0 0 0 0 -2 1 -5 -1 0 -4 4 1 1 0 0 0 -2 -1 1 1 0 0 1 0 -1 0 0 1 -1 0
255024 0 -336 0 36 -126 -16 -16 4 -1 0 0 0 6 -6 0 0 0 0 0 0 0 -1 0 2 2 2 0 1 -1 0 -1 0 0 0 0 0 -1
""".strip().splitlines()]

orders = [1,2,2,3,3,3,4,4,5,5,6,6,6,6,6,7,8,8,8,9,9,10,10,11,12,12,12,14,15,15,18,20,21,22,23,24,24,30]
N = [G,190080,2903040,9072,58320,699840,3072,46080,1200,6000,144,216,432,2592,8640,252,128,768,768,486,972,80,240,110,144,192,576,84,120,240,108,80,252,110,253,192,192,240]
C = [G,190080,2903040,4536,29160,349920,1536,23040,300,1500,72,108,216,1296,4320,42,32,192,192,81,162,20,60,22,36,48,144,14,15,30,18,20,21,22,23,24,24,30]
maps = [[],[0],[0],[0],[0],[0],[2],[2],[0],[0],[3,1],[4,1],[4,2],[5,2],[5,2],[0],[6],[6],[6],[5],[5],[8,1],[9,2],[0],[12,7],[14,6],[14,7],[15,2],[8,4],[9,5],[20,13],[22,7],[15,3],[23,1],[0],[25,18],[25,17],[29,22,14]]
sizes = [G//z*int(totient(o)) for o,z in zip(orders,N)]
assert len(T)==38 and all(len(row)==38 for row in T) and sum(sizes)==G
t = np.array(T,dtype=np.int64)
gram = (t*np.array(sizes,dtype=np.int64))@t.T
packet = [int(x)//G for x in gram.diagonal()]
assert np.array_equal(gram,np.diag([G*u for u in packet]))
assert packet.count(1)==34 and packet.count(2)==4
assert sum(s//(G//c) for s,c in zip(sizes,C))==sum(packet)==42
maps = [dict(zip(sorted(factorint(o)),a,strict=True)) for o,a in zip(orders,maps)]
def power(i,k):
    for p,e in factorint(gcd(orders[i],k)).items():
        for _ in range(e): i=maps[i][p]
    return i
def passes_cycles(v):
    for i,o in enumerate(orders):
        for d in divisors(o):
            s=sum(int(mobius(d//k))*v[power(i,k)] for k in divisors(d))
            if s<0 or s%d:return False
    return True

# Join the two halves by degree, not by enumerating their Cartesian
# product. Indexing the small half by exact degree skips no divisor.
src = r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdint>
using namespace std;
using Z=int64_t;
constexpr int R=38,K=17;
constexpr Z G=495766656000LL;
struct Test{int col,step,top;};
struct Target{int n; vector<Test> tests;};
int main(){
    int T[R][R];Z N[R];int o[R];
    for(auto &row:T) for(int &x:row)cin>>x;
    for(auto &z:N)cin>>z;for(auto &d:o)cin>>d;
    int nd;cin>>nd;
    vector<int> deg(nd);
    vector<Target> targets;
    int lim[R]={};
    for(int j=1;j<R;j++){lim[j]=1;for(int i=1;i<R;i++)lim[j]+=max(T[i][j],0);}
    for(int &n:deg){
        cin>>n;Z h=G/n;
        Target t{n,{}};
        for(int j=1;j<R;j++){
            Z s=N[j]/gcd(h,N[j]);
            int top=h%o[j] ? 0 : min(n,lim[j]);
            t.tests.push_back({j,(int)min(s,(Z)lim[j]+1),top});
        }
        sort(t.tests.begin(),t.tests.end(),[&](Test x,Test y){
            return (Z)(1+x.top/x.step)*(1+lim[y.col]) <
                   (Z)(1+y.top/y.step)*(1+lim[x.col]);});
        targets.push_back(t);
    }
    int hi=0;
    for(int j=1;j<=K;j++)hi+=T[j][0];
    vector<int> head(hi+1,-1), next(1<<K);
    vector<array<int,R>> small(1<<K);
    for(int m=0;m<(1<<K);m++){
        if(m){int i=1+__builtin_ctz(m);
            for(int j=0;j<R;j++)small[m][j]=small[m&(m-1)][j]+T[i][j];}
        int d=small[m][0];next[m]=head[d];head[d]=m;
    }
    int y[R];fill(y,y+R,1);
    int last=0;
    for(int i=0;i<1<<(R-1-K);i++){
        int m=i^(i>>1);
        if(i){int bit=__builtin_ctz(m^last),sign=(m&(1<<bit))?1:-1;
            for(int j=0;j<R;j++)y[j]+=sign*T[K+1+bit][j];}
        last=m;
        int b=lower_bound(deg.begin(),deg.end(),y[0])-deg.begin();
        for(;b<nd && deg[b]<=y[0]+hi;b++){
            const Target &t=targets[b];
            for(int a=head[t.n-y[0]];a!=-1;a=next[a]){
                bool ok=true;
                for(auto test:t.tests){
                    int v=y[test.col]+small[a][test.col];
                    if(v<0 || v>test.top || v%test.step){ok=false;break;}
                }
                if(ok)cout<<(((Z)m<<K)+a)<<'\n';
            }
        }
    }
}'''
ds = [int(n) for n in divisors(G) if 1<n<=sum(x[0] for x in T)]
data = "\n".join(" ".join(map(str,row)) for row in T+[N,orders,[len(ds)],ds])
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"sieve")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",exe,"-"],
                   input=src,text=True,check=True)
    ans = subprocess.run([exe],input=data,text=True,capture_output=True,check=True)
masks = list(map(int,ans.stdout.split()))
assert len(set(masks))==len(masks) and 1<<(4-1) in masks
print("Co3: all",2**37-1,"nontrivial packet sums searched;",
      len(ds),"eligible index divisors;",len(masks),"pass cyclic intersection divisibility",flush=True)
rows = []
for m in masks:
    inds = [0]+[i for i in range(1,38) if m>>(i-1)&1]
    v = [sum(T[i][j] for i in inds) for j in range(38)]
    n = v[0]
    assert G%n==0 and min(v)>=0 and sum(x*y for x,y in zip(sizes,v))==G
    h = G//n
    if any((G//c)*y%n for c,y in zip(C,v)):continue
    if not passes_cycles(v):continue
    counts=[s*y//n for s,y in zip(sizes,v)]
    assert sum(counts)==h and all(c*n==s*y for c,s,y in zip(counts,sizes,v))
    # Frobenius divisibility in H: |{x in H : x^k=1}| is a multiple of k for k|h.
    if any(sum(c for c,o in zip(counts,orders) if k%o==0)%k for k in divisors(h)):continue
    D = sum(s for s,y in zip(sizes,v) if not y)
    rows.append((Fraction(D,G),n,D,sum(packet[i] for i in inds),inds))
rows.sort()
assert any(x[1:3]==(276,158406494400) for x in rows)
print("Co3 surviving necessary coset profiles",len(rows),"indices",sorted({x[1] for x in rows}))
print("Co3 smallest profiles (delta, degree, D, rank, packet rows):",rows[:12])
print("Below 89/325:",[x for x in rows if x[0]<Fraction(89,325)])
print("Below McL's attained 2197/7425:",sum(x[0]<Fraction(2197,7425) for x in rows))
```
