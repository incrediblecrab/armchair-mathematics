```python
import itertools, math, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
from functools import cache

# Check census completeness independently: count labelled cubic graphs by
# exposing a vertex's whole neighbourhood, then subtract disconnected graphs.
@cache
def degree_count(a):
    if not any(a):
        return 1
    d = max(i+1 for i,t in enumerate(a) if t)
    b = list(a)
    b[d-1] -= 1
    ans = 0
    for x in range(min(b[0],d)+1):
        for y in range(min(b[1],d-x)+1):
            z = d-x-y
            if z > b[2]:
                continue
            c = (b[0]-x+y, b[1]-y+z, b[2]-z)
            ans += math.prod(math.comb(s,t) for s,t in zip(b,(x,y,z))) * degree_count(c)
    return ans

@cache
def connected(n):
    return degree_count((0,0,n)) - sum(
        math.comb(n-1,j-1)*connected(j)*degree_count((0,0,n-j))
        for j in range(2,n,2))

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=unsigned;
using F=uint64_t;
int n;
int lo(U a){return __builtin_ctz(a);}
struct G{
    array<U,16>a{};array<F,16>h{};
    void edge(int u,int v){a[u]^=1u<<v;a[v]^=1u<<u;}
    auto edges()const{
        vector<pair<int,int>> E;
        for(int v=1;v<n;++v)for(int u=0;u<v;++u)if(a[v]>>u&1)E.emplace_back(u,v);
        return E;
    }
    bool conn(int u=-1,int v=-1)const{
        U b=1,s=1;
        while(b){U t=0;for(;b;b&=b-1){int i=lo(b);U p=a[i];
            if(i==u)p&=~(1u<<v);if(i==v)p&=~(1u<<u);t|=p;}
            b=t&~s;s|=b;}
        return __builtin_popcount(s)==n;
    }
    auto key(){
        for(int u=0;u<n;++u){array<int,16>d{},e{};d[u]=1;F z=0;
            for(int j=0;j<9;++j){for(int v=0;v<n;++v){
                int s=0;for(U p=a[v];p;p&=p-1)s+=d[lo(p)];e[v]=s;}
                d.swap(e);z=z*999983+d[u];}h[u]=z;}
        auto t=h;sort(t.begin(),t.begin()+n);return t;
    }
    string g6()const{
        string s(1,char(63+n));int b=0,k=0;
        for(int v=1;v<n;++v)for(int u=0;u<v;++u){b=2*b+((a[v]>>u)&1);
            if(++k==6){s+=char(b+63);b=k=0;}}
        if(k)s+=char((b<<(6-k))+63);return s;
    }
};
int maps(const G&A,const G&B,bool all){
    array<U,16> avail{};
    for(int u=0;u<n;++u)for(int v=0;v<n;++v)if(A.h[u]==B.h[v])avail[u]|=1u<<v;
    auto rec=[&](auto&&rec,U todo,array<U,16> p)->int{
        if(!todo)return 1;
        int u=-1,best=17;
        for(U q=todo;q;q&=q-1){int i=lo(q),k=__builtin_popcount(p[i]);
            if(!k)return 0;if(k<best)best=k,u=i;}
        todo^=1u<<u;int ans=0;
        for(U q=p[u];q;q&=q-1){int j=lo(q);auto t=p;
            for(U r=todo;r;r&=r-1){int i=lo(r);
                t[i]&=((A.a[u]>>i&1)?B.a[j]:~B.a[j])&~(1u<<j);}
            ans+=rec(rec,todo,t);if(!all&&ans)return ans;
        }return ans;
    };return rec(rec,(1u<<n)-1,avail);
}
int main(){
    vector<G> old(1);n=4;for(int u=0;u<n;++u)for(int v=0;v<u;++v)old[0].edge(u,v);
    for(n=6;n<=16;n+=2){
        vector<G> cur;map<array<F,16>,vector<int>> buckets;
        for(auto&A:old){auto E=A.edges();int x=n-2,y=n-1;
            for(int i=0;i<int(E.size());++i)for(int j=0;j<i;++j){
                auto [a,b]=E[i];auto [c,d]=E[j];G s=A;
                s.edge(a,b);s.edge(c,d);s.edge(x,y);
                for(auto t:{array<int,4>{a,b,c,d},{a,c,b,d},{a,d,b,c}}){
                    if(t[0]==t[1]||t[2]==t[3])continue;
                    G g=s;g.edge(x,t[0]);g.edge(x,t[1]);g.edge(y,t[2]);g.edge(y,t[3]);
                    if(!g.conn())continue;
                    auto &ids=buckets[g.key()];bool seen=false;
                    for(auto id:ids)if(maps(g,cur[id],false)){seen=true;break;}
                    if(!seen){ids.push_back(cur.size());cur.push_back(g);}
                }
            }
        }
        old.swap(cur);if(n<14)continue;
        for(auto&g:old){bool bl=true;for(auto [u,v]:g.edges())if(!g.conn(u,v)){bl=false;break;}
            cout<<n<<" "<<g.g6()<<" "<<maps(g,g,true)<<" "<<int(bl)<<"\n";}
    }
}
'''

def g6edges(code):
    n = ord(code[0])-63
    stream = (bool((ord(c)-63)&(1<<j)) for c in code[1:] for j in reversed(range(6)))
    return n, [(u,v) for v in range(1,n) for u in range(v) if next(stream)]

def screen(code):
    n,E=g6edges(code)
    adj=[0]*n
    tree=[[] for _ in adj]
    par=list(range(n))
    def root(i):
        while i!=par[i]:
            i=par[i]
        return i
    H=[0]*len(E)
    k=0
    for i,(u,v) in enumerate(E):
        adj[u]|=1<<v;adj[v]|=1<<u
        if root(u)!=root(v):
            par[root(u)]=root(v)
            tree[u].append((v,i));tree[v].append((u,i))
        else:
            h=H[i]=1<<k;k+=1
            def path(x,prev):
                if x==v: return True
                for y,j in tree[x]:
                    if y!=prev and path(y,x):
                        H[j]|=h
                        return True
                return False
            assert path(u,-1)
    def vertices(b):
        while b:
            z=b&-b;b-=z
            yield z.bit_length()-1
    def packs(r):
        near=[1<<u for u in range(n)]
        for _ in range(r):
            near=[b|union_adj(b) for b in near]
        def generate(m,t):
            yield t
            while m:
                z=m&-m;m-=z
                yield from generate(m&~near[z.bit_length()-1],t|z)
        return list(generate((1<<n)-1,0))
    def union_adj(b):
        out=0
        for u in vertices(b): out|=adj[u]
        return out
    ds=packs(3)
    unions=set()
    for c in packs(2):
        bad=c|union_adj(c)
        unions.update(c|d for d in ds if not bad&d)
    inc=[[] for _ in adj]
    for h,(u,v) in zip(H,E):
        inc[u].append(h);inc[v].append(h)
    assert all(len(s)==3 and s[0]^s[1]^s[2]==0 for s in inc)
    allsynd=set(range(1<<k))
    missing=allsynd.copy()
    for t in sorted(unions,key=int.bit_count,reverse=True):
        pivot={}
        for u in vertices(t):
            for h in inc[u][:2]:
                while h:
                    b=h.bit_length()
                    if b not in pivot:
                        pivot[b]=h
                        break
                    h^=pivot[b]
        if len(pivot)==k: return [], True
        span={0}
        for h in pivot.values(): span.update([z^h for z in span])
        missing.difference_update(span)
        if not missing: return [], False
    return sorted(missing),False

with tempfile.TemporaryDirectory() as td:
    w=Path(td)
    (w/"g.cpp").write_text(cpp)
    c=subprocess.run(["g++","-O3","-std=c++17",str(w/"g.cpp"),"-o",str(w/"g")],capture_output=True,text=True)
    assert c.returncode==0,c.stderr
    rows=subprocess.check_output([str(w/"g")],text=True).splitlines()
for n in (14,16):
    t=time.monotonic()
    group=[(s,int(a),int(bl)) for nn,s,a,bl in map(str.split,rows) if int(nn)==n]
    mass=sum(math.factorial(n)//a for _,a,_ in group)
    assert mass==connected(n)
    print("order",n,"verified labelled connected census",mass,"classes",len(group),flush=True)
    hist=Counter()
    for s,a,bl in group:
        if not bl: continue
        miss,whole=screen(s)
        hist[len(miss),whole]+=1
        if miss: print("residual",repr(s),miss,"|Aut|",a,flush=True)
    print("hist (missing,full-rank basis found before stopping)",sorted(hist.items()),
          "screen seconds",round(time.monotonic()-t,2),flush=True)
```
