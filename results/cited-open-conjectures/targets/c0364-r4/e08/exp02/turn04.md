```python
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from math import lcm
from itertools import product
import shutil, subprocess, time
import numpy as np
from scipy.optimize import linprog

# At any scale, z>x implies x<1 in normalized units, so changing g1
# to 1 preserves that witness. Also mu2>=t+1, and mu8<=a[3,3]<1
# by following the ballot inequalities up the last diagonal.
# Start with the entire tail<=2 box; then take a reproducible sample
# with larger tails. Keep ALL positive reduced base counts <=3.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;
using K=uint64_t;
struct Shape{array<int,8> r,g;};
struct Enum{
 Shape s;int a[8][8]{},c[8]{};
 unordered_map<K,int> counts;
 void row(int i){
   if(i==8){
     if(c[1]<=s.r[0] || c[7])return;
     K k=0;for(int j=6;j>=0;--j)k=(k<<6)|c[j];
     int &n=counts[k];if(n<4)++n;return;
   }
   rec(i,i,s.r[i],i?s.g[i-1]+s.r[i-1]:s.r[0]);
 }
 void rec(int i,int j,int rem,int lim){
   if(rem>lim)return;
   int hi=j?min(rem,c[j-1]-c[j]):rem;
   if(j==7)hi=0;
   for(int q=j?0:rem;q<=hi;++q){
     c[j]+=q;a[i][j]=q;
     if(j)rec(i,j-1,rem-q,lim-a[i-1][j-1]);else row(i+1);
     c[j]-=q;
   }
 }
};
int main(){
 vector<Shape> small,large;mt19937 rng(732419);
 for(int t=2;t<=6;++t){
   Shape s{};s.r={t,t,1,0,0,0,0,0};s.g[0]=s.g[1]=1;
   auto f=[&](auto &&self,int i)->void{
     if(i==8){( *max_element(s.r.begin()+3,s.r.end())<=2?small:large).push_back(s);return;}
     for(s.r[i]=1;s.r[i]<=4;++s.r[i])
       for(s.g[i-1]=max(0,s.r[i]-s.r[i-1]);s.g[i-1]<=s.r[i];++s.g[i-1])self(self,i+1);
   };f(f,3);
 }
 shuffle(large.begin(),large.end(),rng);
 auto run=[&](const vector<Shape>&sh,int limit,int sec,int tier){
   auto st=chrono::steady_clock::now();int done=0;
   for(const auto&s:sh){
     Enum e;e.s=s;e.row(0);
     for(auto [k0,n]:e.counts)if(n<=3){
       K k=k0;
       cout<<tier<<' '<<n;
       for(int x:s.r)cout<<' '<<x;
       for(int j=0;j<7;++j)cout<<' '<<s.g[j];
       for(int j=0;j<8;++j,k>>=6)cout<<' '<<(k&63);
       cout<<'\n';
     }
     if(++done==limit || chrono::duration<double>(chrono::steady_clock::now()-st).count()>sec)break;
   }
   cerr<<"tier="<<tier<<" completed_shapes="<<done<<" universe="<<sh.size()<<endl;
 };
 run(small,small.size(),65,2);run(large,6000,35,4);
}
'''

# b = (r_1,...,r_8, g_1,...,g_7, mu_1,...,mu_8).
# Encode the row sums, contents, ballot, column strictness, and
# nonnegativity in integer matrices. Each column of E or U indexes
# one a_ij (number of j's in row i). Use explicit nonnegativity so a
# dual certificate is checkable without interpreting solver bounds.
keys=[(i,j) for i in range(8) for j in range(i+1)]
unit={k:np.eye(36,dtype=np.int64)[p] for p,k in enumerate(keys)}
B=np.eye(23,dtype=np.int64)
Z=np.zeros(36,dtype=np.int64)
def S(seq): return sum(seq,Z.copy())
E=[]; F=[]; U=[]; V=[]
for i in range(8):
    E.append(S(unit[i,j] for j in range(i+1))); F.append(B[i])
for j in range(7): # last content follows by total size
    E.append(S(unit[i,j] for i in range(j,8))); F.append(B[15+j])
for i in range(1,8):
    for j in range(i+1):
        U.append(S(unit[i,h] for h in range(j+1))-S(unit[i-1,h] for h in range(j)))
        V.append(B[8+i-1])
    for j in range(1,i+1):
        U.append(S(unit[h,j] for h in range(j,i+1))-S(unit[h,j-1] for h in range(j-1,i)))
        V.append(0*B[0])
for k in keys:
    U.append(-unit[k]); V.append(0*B[0])
E,F,U,V=map(np.array,(E,F,U,V))
obj=unit[2,1]-unit[1,0]
def exact(v):
    rats=[Fraction(float(x)).limit_denominator(10000) for x in v]
    den=lcm(*(x.denominator for x in rats))
    if den>10**7: raise ArithmeticError(("large denominator",den))
    return np.array([int(x*den) for x in rats],dtype=np.int64),den
def optimize(b):
    ans=linprog(-obj,A_ub=U,b_ub=V@b,A_eq=E,b_eq=F@b,
                bounds=(None,None),method="highs-ds")
    assert ans.success,ans.message
    if ans.fun < -1e-8:
        x,d=exact(ans.x)
        assert np.all(U@x<=d*(V@b)) and np.array_equal(E@x,d*(F@b)) and obj@x>0
        return None,(d,x.tolist())
    mult,d=exact(np.r_[-ans.ineqlin.marginals,-ans.eqlin.marginals])
    a,h=np.split(mult,[len(U)])
    assert np.all(a>=0) and np.array_equal(a@U+h@E,d*obj)
    cut=a@V+h@F
    assert cut@b<=0
    return cut,None

with TemporaryDirectory(prefix="lr_ballot_exact_") as name:
    p=Path(name)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    with (p/"data").open("w") as out:
        subprocess.run([str(p/"s")],stdout=out,check=True,timeout=125)
    data=np.loadtxt(p/"data",dtype=np.int64,ndmin=2)
    print("records",len(data),flush=True)
    cuts=[]; start=time.monotonic()
    for tier in (2,4):
        rows=data[data[:,0]==tier]; b=rows[:,2:]
        todo=np.arange(len(b))
        for cut in cuts: todo=todo[b[todo]@cut>0]
        hits=[]; initial=len(todo)
        while len(todo) and time.monotonic()-start<135:
            q=todo[len(todo)//2]; cut,hit=optimize(b[q])
            if hit is None:
                cuts.append(cut)
                todo=todo[b[todo]@cut>0]
            else:
                print("POSITIVE tier,base,r,g,mu =",rows[q].tolist(),
                      "denominator, triangular row multiplicities =",hit,flush=True)
                hits.append(q);todo=todo[todo!=q]
                if len(hits)>=3: break
        print("tier",tier,"base_1_2_3",np.bincount(rows[:,1],minlength=4)[1:].tolist(),
              "uncovered_before_new_cuts",initial,"cumulative_exact_duals",len(cuts),
              "positive",len(hits),"unresolved",len(todo),flush=True)
```
