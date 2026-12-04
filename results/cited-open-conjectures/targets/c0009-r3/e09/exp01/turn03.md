```python
import base64, itertools as it, json, pathlib, subprocess, tempfile, time, zlib
from collections import Counter, defaultdict
from functools import lru_cache

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U t){return __builtin_popcount(t);}
int r,q,h,ex,lim,Y[5],a[9],b[9],inc[5],cost[32],hit[32];
vector<int> ind,types;
vector<array<int,32>> aut;
long long leaves,passed;
bool independent(const U*g,U pool,int k){
    while(pc(pool)>=k){
        if(k<=1)return true;
        int i=__builtin_ctz(pool);pool&=pool-1;
        if(independent(g,pool&~g[i],k-1))return true;
    }
    return false;
}
void check(){
    ++leaves;U g[22]{};
    auto join=[&](int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;};
    for(int x=0;x<r;x++)g[x]=Y[x];
    for(int i=0;i<q;i++){
        for(int x=0;x<r;x++)if(a[i]>>x&1)join(r+i,x);
        for(int j=0;j<9;j++)if(!(a[i]&b[j]))join(r+i,r+q+j);
    }
    for(int j=0;j<9;j++)for(int x=0;x<r;x++)if(b[j]>>x&1)join(r+q+j,x);
    U nines=0;
    for(int i=0;i<22;i++){
        int d=pc(g[i]);if(d>9)return;
        if(d==9)nines|=1u<<i;
    }
    if(r==5)for(int i=0;i<22;i++)if((nines>>i&1)&&(nines&g[i]))return;
    for(int i=0;i<22;i++)for(int j=0;j<i;j++)
        if(!(g[i]>>j&1)&&!(g[i]&g[j]))return;
    if(independent(g,(1u<<22)-1,10))return;
    ++passed;
    for(int i=0;i<22;i++)printf("%u%c",g[i],i==21?'\n':' ');
}
void genB(int k,int st,int budget,int sum,int sumA){
    if(k==9){if(r==5||sum>=sumA)check();return;}
    for(int j=st;j<(int)types.size();j++){
        int t=types[j],c=cost[t];if(c*(9-k)>budget)break;
        bool ok=true;
        for(int x=0;x<r;x++)if((t>>x&1)&&inc[x]>=9)ok=false;
        if(!ok)continue;
        b[k]=t;for(int x=0;x<r;x++)inc[x]+=(t>>x)&1;
        genB(k+1,j,budget-c,sum+pc(t),sumA);
        for(int x=0;x<r;x++)inc[x]-=(t>>x)&1;
    }
}
void finish(int sum){
    int slack=ex+sum+9*q-91;if(slack<0)return;
    for(int t:ind){
        int n=0;for(int i=0;i<q;i++)n+=!(t&a[i]);
        if(n+pc(t)>9)return;
        hit[t]=n;
    }
    for(auto &p:aut){
        array<int,9> z{};for(int i=0;i<q;i++)z[i]=p[a[i]];
        sort(z.begin(),z.begin()+q);
        if(lexicographical_compare(z.begin(),z.begin()+q,a,a+q))return;
    }
    for(int x=0;x<r;x++)inc[x]=pc(Y[x])+q-hit[1<<x];
    types.clear();
    for(int t:ind){
        cost[t]=q-hit[t]-pc(t);
        if(cost[t]<0||cost[t]>slack)continue;
        bool ok=true;
        for(int x=0;x<r;x++)if(!(t>>x&1)&&!(Y[x]&t)){
            bool found=false;for(int i=0;i<q;i++)if(!(t&a[i])&&(a[i]>>x&1))found=true;
            if(!found){ok=false;break;}
        }
        if(ok)types.push_back(t);
    }
    if(find(types.begin(),types.end(),0)==types.end())return;
    sort(types.begin(),types.end(),[](int s,int t){return cost[s]!=cost[t]?cost[s]<cost[t]:s<t;});
    b[0]=0;genB(1,0,slack,0,sum);
}
void genA(int k,int st,int sum){
    if(ex+sum>lim)return;
    if(k==q){finish(sum);return;}
    for(int j=st;j<(int)ind.size();j++){a[k]=ind[j];genA(k+1,j,sum+pc(a[k]));}
}
int main(int argc,char**argv){
    r=atoi(argv[1]);h=atoi(argv[2]);q=13-r;lim=r==4?18:26;
    int bit=0;
    for(int i=0;i<r;i++)for(int j=0;j<i;j++,bit++)if(h>>bit&1){Y[i]|=1<<j;Y[j]|=1<<i;ex++;}
    for(int t=0;t<(1<<r);t++){
        bool ok=true;for(int x=0;x<r;x++)if((t>>x&1)&&(Y[x]&t))ok=false;
        if(ok)ind.push_back(t);
    }
    vector<int> p(r);for(int x=0;x<r;x++)p[x]=x;
    while(next_permutation(p.begin(),p.end())){
        array<int,32> f{};for(int t=1;t<(1<<r);t++)f[t]=f[t&(t-1)]|(1<<p[__builtin_ctz(t)]);
        bool ok=true;for(int x=0;x<r;x++)if(f[Y[x]]!=Y[p[x]])ok=false;
        if(ok)aut.push_back(f);
    }
    genA(1,0,0);fprintf(stderr,"%lld %lld",leaves,passed);
}
'''
@lru_cache(maxsize=16384)
def canon(adj):
    n=len(adj)
    def rec(P):
        while True:
            masks=[sum(1<<v for v in c) for c in P]
            Q=[]
            for c in P:
                buckets=defaultdict(list)
                for v in c:
                    buckets[tuple((adj[v]&s).bit_count() for s in masks)].append(v)
                Q.extend(buckets[k] for k in sorted(buckets))
            if len(Q)==len(P):
                break
            P=Q
        if len(P)==n:
            p=tuple(c[0] for c in P)
            return tuple(sum(1<<j for j,u in enumerate(p) if adj[v]>>u&1) for v in p),[p]
        _,k=min((len(c),k) for k,c in enumerate(P) if len(c)>1)
        best=None
        for v in P[k]:
            key,orders=rec(P[:k]+[[v],[i for i in P[k] if i!=v]]+P[k+1:])
            if best is None or key<best:
                best,perms=key,orders[:]
            elif key==best:
                perms.extend(orders)
        return best,perms
    return rec([list(range(n))])

def compress(g):
    rows=list(dict.fromkeys(g))
    rep=[g.index(t) for t in rows]
    adj=tuple(sum(1<<j for j,v in enumerate(rep) if t>>v&1) for t in rows)
    wt=tuple(g.count(t) for t in rows)
    key,perms=canon(adj)
    return key,min(tuple(wt[v] for v in p) for p in perms)

jobs={4:[0,32,48,33,56,13,45],5:[0,512,5,514,560,608,517,45,960,624,101,433,613,222]}
groups=defaultdict(set)
with tempfile.TemporaryDirectory(prefix="p10-") as tmp:
    w=pathlib.Path(tmp)
    (w/"g.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(w/"g.cpp"),"-o",str(w/"g")],check=True)
    for r,hs in jobs.items():
        for h in hs:
            start=time.monotonic()
            p=subprocess.run([str(w/"g"),str(r),str(h)],capture_output=True,check=True)
            keys=set()
            for s in p.stdout.splitlines():
                adj,wt=compress(tuple(map(int,s.split())))
                groups[adj].add(wt)
                keys.add((adj,wt))
            print("branch",r,h,"leaves/accepted",p.stderr.decode(),"distinct",len(keys),
                  "cumulative",sum(map(len,groups.values())),"sec",round(time.monotonic()-start,2),flush=True)
items=sorted((adj,sorted(ws)) for adj,ws in groups.items())
counts=Counter()
for adj,ws in items:
    for wt in ws:
        counts[sum(wt[i]*wt[j] for i,j in it.combinations(range(len(wt)),2) if adj[i]>>j&1)]+=1
print("by blue edges",sorted(counts.items()))
print("bases (adjacency masks, number of weight vectors)",[(a,len(v)) for a,v in items])
data=json.dumps(items,separators=(",",":")).encode()
print("CENSUS",base64.b85encode(zlib.compress(data,9)).decode())
```
