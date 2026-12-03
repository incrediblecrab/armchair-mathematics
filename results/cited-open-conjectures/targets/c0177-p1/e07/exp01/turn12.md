```python
from itertools import product, permutations, combinations
from functools import lru_cache
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Compute a whole pentagon's response, not a witness with fixed rim edges.
# Each spoke is low; the two ends negotiate opposite signs and D-bounds
# 1 and 2. All 4^5 negotiations are tested for each pentagon layout.
families=[("GFwaKK",0),("I@OZCMgs?",0),("IsLR?CDAW",0),
          ("O]ooOC@?OG?B?J?C?CGCB",5),("IFGaIQEaO",0),
          ("MFwaK?@?gH?@?D?P_",0),("G@Umf?",0)]
def bits(m):
    while m:
        z=m&-m;m^=z;yield z.bit_length()-1
def profiles(code,v):
    g=nx.from_graph6_bytes(code.encode()); order=sorted(g[v]);g.remove_node(v)
    assert nx.is_connected(g) and not any(g.has_edge(i,j) for i,j in combinations(order,2))
    order+=sorted(set(g)-set(order)); n=len(order);full=(1<<n)-1
    dist=dict(nx.all_pairs_shortest_path_length(g))
    ball=[[sum(1<<j for j,y in enumerate(order) if dist[x][y]<=r) for x in order] for r in range(4)]
    adj=[m^(1<<i) for i,m in enumerate(ball[1])]
    def packs(av,r,u=0):
        yield u
        while av:
            b=av&-av;av^=b
            yield from packs(av&~ball[r][b.bit_length()-1],r,u|b)
    @lru_cache(None)
    def bp(rem):
        poss={0}
        while rem:
            level=rem&-rem; side=0; signs=[0,0]
            while level:
                rem^=level;signs[side]|=level;z=0
                for j in bits(level):z|=adj[j]
                if z&signs[side]:return ()
                side^=1;level=z&rem
            poss={m|(s&7) for m in poss for s in signs}
        return tuple(poss)
    def depths(high,r):
        return tuple(next((j for j in range(r) if high&ball[j][i]),r) for i in range(3))
    ds=[(m,depths(m,3)) for m in packs(full,3)]; result=set()
    for c in packs(full,2):
        cc=depths(c,2)
        for d,dd in ds:
            if c&d:continue
            for b in bp(full^c^d):
                result.add(tuple((2 if c>>i&1 else 3 if d>>i&1 else b>>i&1,cc[i],dd[i]) for i in range(3)))
    return result
contracts=list(product(range(2),range(3),range(4)))
@lru_cache(None)
def supp(k,c,d):
    return sum(1<<j for j,(l,a,b) in enumerate(contracts) if (k>=2 or k==l) and a<=c and b<=d)
data=[]; labels=[]; counts=[]
for f in families:
    t=profiles(*f)
    for p in permutations(range(3)):
        a=[[0]*24 for _ in range(4)]
        for row in t:
            left,right,(k,c,d)=[row[i] for i in p]
            if k>=2:continue
            for s in range(min(d,2)):
                for l in bits(supp(*left)):
                    a[2*k+s][23-l]|=supp(*right)
        m=tuple(sum(a,[]))
        if m not in data:
            data.append(m);labels.append((f,p))
    counts.append(len(data))
print("oriented restricted tables per prefix",counts,"labels",list(enumerate(labels)),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;using B=uint64_t;
using M=array<U,24>;using V=array<B,16>;using W=array<int,5>;
struct Packed{array<B,9>a{};};
M mul(const M&a,const M&b){
    M c{};for(int i=0;i<24;i++)for(U s=a[i];s;s&=s-1)c[i]|=b[__builtin_ctz(s)];
    return c;
}
M tr(const M&a){M b{};for(int i=0;i<24;i++)for(U s=a[i];s;s&=s-1)b[__builtin_ctz(s)]|=1u<<i;return b;}
Packed pack(const M&m){
    Packed p;for(int i=0;i<24;i++){
        int n=24*i,k=n/64,r=n%64;p.a[k]|=B(m[i])<<r;
        if(r>40)p.a[k+1]|=m[i]>>(64-r);
    }
    return p;
}
bool hits(const Packed&a,const Packed&b){
    for(int k=0;k<9;k++)if(a.a[k]&b.a[k])return true;
    return false;
}
int sz(const V&v){int n=0;for(auto u:v)n+=__builtin_popcountll(u);return n;}
bool sub(const V&a,const V&b){for(int i=0;i<16;i++)if(a[i]&~b[i])return false;return true;}
int digit(int w,int i){return (w>>(2*i))&3;}
V spin(const V&a,int sh){
    V b{};for(int j=0;j<1024;j++)if(a[j/64]>>(j%64)&1){
        int w=0;for(int i=0;i<5;i++)w|=digit(j,(i+sh)%5)<<(2*i);
        b[w/64]|=B(1)<<(w%64);
    }return b;
}
V other(const V&a){
    V b{};for(int j=0;j<1024;j++)if(a[j/64]>>(j%64)&1){
        int w=0;for(int i=0;i<5;i++)w|=(3-digit(j,i))<<(2*((2*i)%5));
        b[w/64]|=B(1)<<(w%64);
    }return b;
}
struct Rel{V v{};W w{};int size=0;};
void test(const vector<M>&all,int L){
    int H=L*4;vector<M>p(H*H);vector<Packed>l(H*H),r(H*H*H);
    for(int a=0;a<H;a++)for(int b=0;b<H;b++){
        auto &m=p[a*H+b];m=mul(all[a],all[b]);l[a*H+b]=pack(m);
        for(int c=0;c<H;c++)r[(a*H+b)*H+c]=pack(tr(mul(m,all[c])));
    }
    vector<Rel> keep;
    long long total=1;for(int i=0;i<5;i++)total*=L;
    int least=1025;W worst{};long long necklaces=0;bool zero=false;
    for(long long z=0;z<total;z++){
        long long t=z;W w;for(int i=4;i>=0;i--){w[i]=t%L;t/=L;}
        W rot=w;bool canonical=true;
        for(int i=0;i<4;i++){rotate(rot.begin(),rot.begin()+1,rot.end());if(rot<w){canonical=false;break;}}
        if(!canonical)continue;
        necklaces++;
        V v{};
        for(int a=0;a<2;a++)for(int b=0;b<4;b++){
            const Packed&u=l[(4*w[0]+a)*H+4*w[1]+b];
            for(int c=0;c<4;c++)for(int d=0;d<4;d++){
                int base=(((4*w[2]+c)*H+4*w[3]+d)*H+4*w[4]);
                for(int e=0;e<4;e++)if(hits(u,r[base+e])){
                    int j=a+4*b+16*c+64*d+256*e;
                    v[j/64]|=B(1)<<(j%64);
                    j^=682;v[j/64]|=B(1)<<(j%64);
                }
            }
        }
        int n=sz(v);
        if(n<least){least=n;worst=w;}
        for(int k=0;k<5;k++){
            bool drop=false;
            for(auto&u:keep)if(u.size<=n&&sub(u.v,v)){drop=true;break;}
            if(!drop){
                keep.erase(remove_if(keep.begin(),keep.end(),[&](const Rel&u){return u.size>n&&sub(v,u.v);}),keep.end());
                keep.push_back({v,w,n});
            }
            if(k!=4){v=spin(v,1);rotate(w.begin(),w.begin()+1,w.end());}
        }
        if(!n){zero=true;break;}
    }
    cout<<"L "<<L<<" ring words "<<total<<" rotation reps visited "<<necklaces<<" complete "<<(!zero)
        <<" min attainable spoke negotiations "<<least<<" at";
    for(auto x:worst)cout<<" "<<x;
    cout<<" minimal ring menus "<<keep.size()<<endl;
    int mn=1025;W a{},b{};
    for(auto&y:keep){
        V t=other(y.v);
        for(auto&x:keep){
            int n=0;for(int i=0;i<16;i++)n+=__builtin_popcountll(t[i]&x.v[i]);
            if(n<mn){mn=n;a=x.w;b=y.w;}
        }
        if(!mn)break;
    }
    cout<<"min compatible negotiations "<<mn<<" ring pair";for(int x:a)cout<<" "<<x;
    cout<<" /";for(int x:b)cout<<" "<<x;cout<<endl;
}
int main(){
    int n,m;cin>>n>>m;vector<int>ls(m);for(auto&x:ls)cin>>x;
    vector<M>all(4*n);for(auto&a:all)for(auto&v:a)cin>>v;
    for(int L:ls)test(all,L);
}
'''
with tempfile.TemporaryDirectory(prefix="pentagon-menus-") as tmp:
    p=Path(tmp);(p/"a.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-march=native","a.cpp","-o","a"],cwd=p,check=True)
    ls=list(dict.fromkeys(counts))
    inp=" ".join(map(str,[len(data),len(ls),*ls,*sum((list(m) for m in data),[])]))
    try:
        r=subprocess.run(["./a"],cwd=p,input=inp,text=True,capture_output=True,timeout=269,check=True)
        print(r.stdout,end="")
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(),end="")
        print("Time limit; only the printed completed cases count.")
```
