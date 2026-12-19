```python
from itertools import combinations as C, combinations_with_replacement as R, permutations
from functools import lru_cache
from pathlib import Path
import tempfile, subprocess, shutil

def types(m):
    F = (1 << m) - 1
    I = [x for x in range(F+1) if not x & (((x << 1) & F) | (x >> (m-1)))]
    sides = [s for s in R(I,3) if s[0]|s[1]|s[2] == F and not s[0]&s[1]&s[2]]
    @lru_cache(None)
    def parts(x):
        if not x: return [()]
        return [(z,)+t for z in I if z & (x & -x) and z & x == z for t in parts(x^z)]
    P = [1<<i | 1<<j for i,j in C(range(m),2) if 1 < j-i < m-1]
    maps = [[sum(1<<((d*i+s)%m) for i in range(m) if x>>i&1) for x in range(F+1)]
            for d in (-1,1) for s in range(m)]
    def ring(cols):
        return tuple(sum(1<<j for j,x in enumerate(cols) if x>>i&1) for i in range(m))
    seen = set()
    for a,b in R(sides,2):
        ab = a+b
        ds = [sum(x>>i&1 for x in ab) for i in range(m)]
        if max(ds)>3: continue
        for w in parts(sum(1<<i for i,d in enumerate(ds) if d==2)):
            key = a,b,tuple(sorted(w))
            if key in seen: continue
            c = ab+w
            if not all(any(x&p==p for x in c) for p in P) or len(set(ring(c)))!=m: continue
            orb = []
            for f in maps:
                u,v = sorted(tuple(sorted(f[x] for x in side)) for side in (a,b))
                orb.append((u,v,tuple(sorted(f[x] for x in w))))
            seen.update(orb)
            u,v,z = min(orb)
            yield (7,56)+ring(u+v+z)

T = [s for m in (4,5,6) for s in sorted(types(m))]
assert len(T)==102
# Any ten-label counterexample must avoid the 91 exhausted rooted types
# everywhere, not just at its designated starting edge.
ids = [0,1,4,52,67]
data = [str(len(ids))]
for h in ids:
    s = T[h]
    rings = set()
    for a,b in ((range(3),range(3,6)),(range(3,6),range(3))):
        for p in permutations(a):
            for q in permutations(b):
                for w in permutations(range(6,10), max(s).bit_length()-6):
                    perm = p+q+w
                    rings.add(tuple(sorted(sum(1<<y for i,y in enumerate(perm) if x>>i&1)
                                           for x in s[2:])))
    print("seed", h, "masks", s, "distinct labelled placements", len(rings), flush=True)
    data.append(" ".join(map(str,(h,len(s),*s,len(rings)))))
    data.extend(" ".join(map(str,z)) for z in sorted(rings))

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using B=__uint128_t;
int tr[120], id[1024], ns, label[5];
unsigned char mp[120][120][120];
vector<int> seed[5];
struct Ring{int t;vector<int> v;};
vector<Ring> rings;
map<B,int> rid;
bool live[5];
int adj[16],vs[16],n;
void init(){
    int z=0;
    for(int x=0;x<1024;x++)if(__builtin_popcount(x)==3){id[x]=z;tr[z++]=x;}
    assert(z==120);
    for(int a=0;a<120;a++)for(int b=0;b<120;b++)if(!(tr[a]&tr[b])){
        int f[10],j=0;
        for(int subset:{tr[a],tr[b],1023^(tr[a]|tr[b])})
            for(int t=subset;t;t&=t-1)f[__builtin_ctz(t)]=j++;
        for(int x=0;x<120;x++){
            int y=0;
            for(int t=tr[x];t;t&=t-1)y|=1<<f[__builtin_ctz(t)];
            mp[a][b][x]=id[y];
        }
    }
}
bool path(int v,int allow,int d){
    int c=adj[v]&allow;
    if(d==5)return c;
    for(;c;c&=c-1)if(path(__builtin_ctz(c),allow&~adj[v],d+1))return true;
    return false;
}
int ctz(int x){return __builtin_ctz(x);}
bool check(const vector<int>& s,const Ring& r){
    n=0;
    for(int x:s)vs[n++]=x;
    for(int x:r.v)if(find(vs,vs+n,x)==vs+n)vs[n++]=x;
    int F=(1<<n)-1;
    fill(adj,adj+n,0);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(tr[vs[i]]&tr[vs[j]]))
        adj[i]|=1<<j,adj[j]|=1<<i;
    for(int i=0;i<n;i++)if(path(i,F^(1<<i),1))return false;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj[i]>>j&1){
        int R=F&~(adj[i]|adj[j]); // endpoints already exclude each other
        for(int z=R;z;z=(z-1)&R){
            int m=__builtin_popcount(z);
            if(m<4||m>6)continue;
            int k=z;
            for(;k;k&=k-1)if(__builtin_popcount(adj[ctz(k)]&z)!=2)break;
            if(k)continue;
            int reach=z&-z, front=reach;
            while(front){
                int v=ctz(front);front&=front-1;
                int add=adj[v]&z&~reach;reach|=add;front|=add;
            }
            if(reach!=z)continue;
            B key=0;
            for(int t=z;t;t&=t-1)key|=B(1)<<mp[vs[i]][vs[j]][vs[ctz(t)]];
            auto it=rid.find(key);
            if(it==rid.end()||!live[it->second])return false;
        }
    }
    return true;
}
int main(){
    init();cin>>ns;assert(ns==5);
    for(int t=0;t<ns;t++){
        int k,c;cin>>label[t]>>k;
        for(int i=0;i<k;i++){int x;cin>>x;seed[t].push_back(id[x]);}
        cin>>c;live[t]=true;
        while(c--){
            Ring r{t,{}};B key=0;
            for(int i=2;i<k;i++){int x;cin>>x;r.v.push_back(id[x]);key|=B(1)<<id[x];}
            assert(rid.emplace(key,t).second);rings.push_back(r);
        }
    }
    for(int round=1;;round++){
        vector<int> del;
        for(int h=0;h<ns;h++)if(live[h]){
            cout<<"round "<<round<<" seed "<<label[h]<<" edge placement counts:";
            bool unsupported=false;
            auto &s=seed[h];
            for(int i=0;i<(int)s.size();i++)for(int j=i+1;j<(int)s.size();j++)
                if(!(tr[s[i]]&tr[s[j]])){
                    vector<int> normalized;
                    for(int x:s)normalized.push_back(mp[s[i]][s[j]][x]);
                    int c=0;
                    for(auto &r:rings)if(live[r.t]&&check(normalized,r))++c;
                    cout<<" "<<i<<"-"<<j<<":"<<c;
                    if(!c)unsupported=true;
                }
            cout<<endl;
            if(unsupported)del.push_back(h);
        }
        if(del.empty())break;
        for(int h:del)live[h]=false;
    }
    cout<<"ten-label remaining:";
    for(int h=0;h<ns;h++)if(live[h])cout<<" "<<label[h];
    cout<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"glue.cpp"
    p.write_text(cpp)
    exe=p.with_suffix("")
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(p),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input="\n".join(data),text=True,check=True)
```
