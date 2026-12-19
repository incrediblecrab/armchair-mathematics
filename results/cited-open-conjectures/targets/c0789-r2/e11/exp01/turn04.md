```python
from itertools import permutations, product
from collections import Counter
import math, os, shutil, subprocess, tempfile
import numpy as np

raw = [
("1012343/2134013/1340132/2403131/1233410/2311304/5121221","5456745/6554451/5544376/6441535/5615434/6135344/5565225"),
("1032143/0312431/3102314/2225111/3411032/4131320/1341203","5456547/4552475/5342734/6623335/7455452/4573324/5143245"),
("1212125/2112251/1122512/2225111/5211212/2151122/1521221","5454567/4554615/5566552/4641553/7453234/6515544/5143643"),
("1212125/2112251/1122512/2225111/5211212/2151122/1521221","5454567/6536235/5524734/4641335/7453452/4575524/5143425")]
J = tuple(range(1,8))
units = (1,2,4,7,8,11,13,14)
v = np.array([tuple(x*s for x,s in zip(p,(1,)+sg))
              for p in permutations(J) for sg in product((1,-1),repeat=6)],dtype=np.int16)
def signed(x):
    return (x+7)%15-7
def vcanon(x):
    return min(tuple((1 if signed(u*x[0])>0 else -1)*signed(u*t) for t in x)
               for u in (1,2,4,7))
def rowcanon(d,n):
    return min(((u*d)%15,tuple(n[(pow(u,-1,15)*r)%15-1] for r in range(1,15)))
               for u in units if (u*d)%15<8)
profiles = {}
for typ,(hs,ass) in enumerate(raw):
    H = np.array([list(map(int,r)) for r in hs.split('/')])
    A = np.array([list(map(int,r)) for r in ass.split('/')])-4
    m=(-v @ A.T)%15
    ds=np.minimum(m,15-m)
    ok=np.all(np.sort(ds,axis=1)==J,axis=1)
    for i,j in zip(*np.where(H*H-A*A==24)):
        ok &= ds[:,i]==np.abs(v[:,j])
    for x in {vcanon(tuple(map(int,x))) for x in v[ok]}:
        full=[None]*7
        for h,a in zip(H,A):
            residue=(-sum(int(b)*t for b,t in zip(a,x)))%15
            d=min(residue,15-residue)
            sign=1 if d==residue else -1
            n=[0]*14
            for z,b,t in zip(h,a,x):
                r=(sign*t)%15
                n[r-1]=int(z+b)//2
                n[14-r]=int(z-b)//2
            assert -sum(r*c for r,c in enumerate(n,1))%15==d
            full[d-1]=rowcanon(d,n)
        profiles.setdefault(tuple(full),set()).add(typ)

# This merging is only for single-seed feasibility: independently relabelled
# rows must NOT be joined directly in a later pair-agreement test.
keys=sorted({k for p in profiles for k in p})
def special(k):
    n=k[1]
    return any(n[j]*n[13-j]==6 for j in range(7))
print("profile signatures for single-row feasibility:",len(profiles),
      "individual row orbits:",len(keys),"six-cross row orbits:",sum(map(special,keys)),flush=True)

# For each cell choose low endpoints X,Y of x->x+j and y+j->y.
# A 44-bit mask records finite tails, finite heads, unordered distances
# within X or within Y, and unordered distances between X and Y.
# Disjoint masks of full union enforce all self-translate and translated
# inverse tests, including no agreement with the unshifted inverse.
cpp=r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct Subs {int m,dist;};
vector<Subs> sub[6];
int ad(int i,int j){int x=abs(i-j);return min(x,15-x);}
int rot(int m,int j){return ((m<<j)|(m>>(15-j)))&32767;}
struct Cell {
    vector<U> opt;
    unordered_set<U> lookup;
    array<int,4> cost;
};
map<array<int,4>,Cell> cache;
Cell& cell(int d,int j,int a,int b){
    array<int,4> key={d,j,a,b};
    auto it=cache.find(key);
    if(it!=cache.end())return it->second;
    Cell& c=cache[key];
    c.cost={a+b,a+b,a*(a-1)/2+b*(b-1)/2,a*b};
    for(auto X:sub[a])for(auto Y:sub[b]){
        if((X.m&Y.m)||(X.dist&Y.dist))continue;
        int xp=rot(X.m,j),yp=rot(Y.m,j);
        int start=X.m|yp,end=xp|Y.m;
        if((X.m&yp)||(xp&Y.m)||(start&1)||(end&(1<<d)))continue;
        int cross=0;
        bool good=true;
        for(int p=X.m;p&&good;p&=p-1)for(int q=Y.m;q;q&=q-1){
            int z=ad(__builtin_ctz(p),__builtin_ctz(q));
            int bit=1<<(z-1);
            if(z==d||(cross&bit)){good=false;break;}
            cross|=bit;
        }
        if(!good)continue;
        U mask=U(start)|(U(end)<<15)|(U(X.dist|Y.dist)<<30)|(U(cross)<<37);
        c.opt.push_back(mask);
        c.lookup.insert(mask);
    }
    return c;
}
vector<Cell*> cs,ord;
U full;
long long ways;
bool firstonly;
void visit(int i,U used){
    if(i+1==(int)ord.size()){
        ways+=ord[i]->lookup.count(full^used);
        return;
    }
    for(U m:ord[i]->opt)if(!(used&m)){
        visit(i+1,used|m);
        if(firstonly&&ways)return;
    }
}
double bin(int n,int k){
    if(k>n)return 0;
    double x=1;
    for(int i=1;i<=k;i++)x=x*(n-i+1)/i;
    return x;
}
int main(){
    for(int m=0;m<32768;m++){
        int n=__builtin_popcount((unsigned)m);
        if(n>4)continue;
        int dist=0;bool ok=true;
        for(int p=m;p;p&=p-1)for(int q=p&(p-1);q;q&=q-1){
            int bit=1<<(ad(__builtin_ctz(p),__builtin_ctz(q))-1);
            if(dist&bit)ok=false;
            dist|=bit;
        }
        if(ok)sub[n].push_back({m,dist});
    }
    int d,all;
    while(cin>>d>>all){
        array<int,14> n;for(auto& x:n)cin>>x;
        cs.clear();
        for(int j=1;j<=7;j++)if(n[j-1]+n[14-j])
            cs.push_back(&cell(d,j,n[j-1],n[14-j]));
        int K=cs.size(),M=(1<<K)-1;
        full=U(32766)|(U(32767^(1<<d))<<15)|(U(127)<<30)|(U(127^(1<<(d-1)))<<37);
        // Select a static search order by estimated work. This changes
        // only branch order, not the exact-cover constraints.
        double pop[128]={},best[128];int take[128]={};
        array<int,4> cap={14,14,7,6};
        pop[0]=1;
        for(int s=1;s<=M;s++){
            int i=__builtin_ctz((unsigned)s),t=s^(1<<i);
            pop[s]=pop[t]*cs[i]->opt.size();
            for(int h=0;h<4;h++){
                int rem=cap[h];
                for(int l=0;l<K;l++)if(t&(1<<l))rem-=cs[l]->cost[h];
                pop[s]*=bin(rem,cs[i]->cost[h])/bin(cap[h],cs[i]->cost[h]);
            }
        }
        best[M]=0;
        for(int s=M-1;s>=0;s--){
            best[s]=1e100;
            for(int i=0;i<K;i++)if(!(s&(1<<i))){
                int t=s|(1<<i);
                double w=best[t]+pop[s]*(t==M?1:cs[i]->opt.size());
                if(w<best[s]){best[s]=w;take[s]=i;}
            }
        }
        ord.clear();
        for(int s=0;s<M;){int i=take[s];ord.push_back(cs[i]);s|=1<<i;}
        firstonly=!all;ways=0;visit(0,0);
        cout<<ways<<'\n';
    }
}
'''
compiler=shutil.which("g++") or shutil.which("clang++")
assert compiler, "no C++ compiler"
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"lift")
    subprocess.run([compiler,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=cpp,text=True,check=True)
    def run(ks,all_solutions):
        data=''.join(' '.join(map(str,(d,int(all_solutions),*n)))+'\n' for d,n in ks)
        out=subprocess.run([exe],input=data,text=True,capture_output=True,check=True).stdout.split()
        assert len(out)==len(ks)
        return dict(zip(ks,map(int,out)))
    sk=[k for k in keys if special(k)]
    nums=run(sk,True)
    print("six-cross seed counts per row orbit (count:frequency):",sorted(Counter(nums.values()).items()),flush=True)
    remaining=[p for p in profiles if all(nums.get(k,1)>0 for k in p)]
    needed=sorted({k for p in remaining for k in p if k not in nums})
    print("after six-cross row lifting:",len(remaining),"signatures;",len(needed),"other rows needed",flush=True)
    nums.update(run(needed,False))
    live=[p for p in remaining if all(nums[k]>0 for k in p)]
    print("other rows with a seed:",sum(nums[k]>0 for k in needed))
    print("all seven rows individually lift:",len(live),"by representative:",
          sorted(Counter(t for p in live for t in profiles[p]).items()))
```
