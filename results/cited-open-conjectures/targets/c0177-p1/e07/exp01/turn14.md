```python
from itertools import product, permutations, combinations
from functools import lru_cache
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Fix only the five D-clearance splits. The spoke signs still adapt jointly.
# Now a fragment may emulate a DIFFERENT template at clearance 1 and at 2.
fs=[("GFwaKK",0),("I@OZCMgs?",0),("IsLR?CDAW",0),("O]ooOC@?OG?B?J?C?CGCB",5),
    ("IFGaIQEaO",0),("MFwaK?@?gH?@?D?P_",0),("G@Umf?",0),
    ("GFwaKK",3),("MrE??C@?hGG`AKAo?",0),("Gie_pK",0),
    ("O]N??CK?OC_G?_?M??o?L",0),("OsCX@D?OG?_C?Q?`?_gOS",0),
    ("I@SaKMoq?",0),("OLP?`A?_?G_cAEAH?W?E@",0),("I]N?GOB?w",0),
    ("M`?GGOPGa@gWe?h??",0),("IFwaGCD_W",0),("EFz_",0),
    ("M@O??SQHQHOoi?s??",11),("O?LS`?_OIAOD_S?_?_GOB",4),
    ("M_CaZa?_?G`BCGGG_",0),("M]@KP?GC?C_b?W?W_",3),
    ("M]@KOo_?gH?G?B?D_",2),("Mia?__`G_B?RB?B?_",2),
    ("MBZ@KA??_OaB?W?W_",6),("Ks??gscIAHHA",0),("IsH@acKBG",0)]
C=list(product(range(2),range(3),range(4)))
@lru_cache(None)
def supp(k,c,d):
    return sum(1<<j for j,(l,a,b) in enumerate(C) if (k>=2 or k==l) and a<=c and b<=d)
def bits(m):
    while m:
        z=m&-m;m^=z;yield z.bit_length()-1
@lru_cache(None)
def rim(a,b):
    return sum(b<<(24*(23-i)) for i in bits(a))
def tables(code,v):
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
    ds=[(m,depths(m,3)) for m in packs(full,3)];result=set()
    for c in packs(full,2):
        cc=depths(c,2)
        for d,dd in ds:
            if c&d:continue
            for b in bp(full^c^d):
                result.add(tuple((2 if c>>i&1 else 3 if d>>i&1 else b>>i&1,cc[i],dd[i]) for i in range(3)))
    out=[]
    for p in permutations(range(3)):
        m=[0,0]
        for row in result:
            l,r,(k,c,d)=[row[i] for i in p]
            if k!=0:continue
            z=rim(supp(*l),supp(*r))
            m[0]|=z
            if d>=2:m[1]|=z
        out.append(tuple(m))
    return out
tabs=[tables(*f) for f in fs]
def minimal(t):
    out=[]
    for m in sorted(set(t),key=lambda x:(x.bit_count(),x)):
        if not any((y&m)==y for y in out):out.append(m)
    return out

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;using B=uint64_t;
using M=array<U,24>;using Z=array<B,9>;
M mul(const M&a,const M&b){M c{};for(int i=0;i<24;i++)for(U s=a[i];s;s&=s-1)c[i]|=b[__builtin_ctz(s)];return c;}
M transpose(const M&a){M b{};for(int i=0;i<24;i++)for(U s=a[i];s;s&=s-1)b[__builtin_ctz(s)]|=1u<<i;return b;}
M flip(const M&a){M b{};for(int i=0;i<24;i++){U x=a[i];b[(i+12)%24]=(x>>12)|((x&4095)<<12);}return b;}
Z pack(const M&m){Z b{};for(int i=0;i<24;i++){int k=24*i/64,r=24*i%64;b[k]|=B(m[i])<<r;if(r>40)b[k+1]|=m[i]>>(64-r);}return b;}
bool hits(const Z&a,const Z&b){for(int i=0;i<9;i++)if(a[i]&b[i])return true;return false;}
using Path=array<M,4>;
struct R{Path m;int n;};
using Chain=vector<R>;
Chain single[2];map<pair<int,int>,Chain> cache;
bool sub(const R&a,const R&b,int n){
 if(a.n>b.n)return false;
 for(int k=0;k<n;k++)for(int i=0;i<24;i++)if(a.m[k][i]&~b.m[k][i])return false;
 return true;
}
const Chain& paths(int mask,int len){
 auto key=make_pair(mask,len);if(cache.count(key))return cache[key];
 if(len==1)return single[mask];
 auto&last=single[(mask>>(len-1))&1];
 auto&prev=paths(mask% (1<<(len-1)),len-1);
 int n=1<<(len-1);map<Path,int> uniq;
 for(auto&u:prev)for(auto&v:last){
  Path p{};int sz=0;
  for(int j=0;j<n;j++){
   p[j]=mul(u.m[j%(n/2)],j<n/2?v.m[0]:flip(v.m[0]));
   for(U x:p[j])sz+=__builtin_popcount(x);
  }
  uniq.emplace(p,sz);
 }
 Chain pool;for(auto&kv:uniq)pool.push_back({kv.first,kv.second});
 sort(pool.begin(),pool.end(),[](auto&a,auto&b){return a.n<b.n;});
 auto&ch=cache[key];
 for(auto&u:pool){bool dominated=false;for(auto&v:ch)if(sub(v,u,n)){dominated=true;break;}
  if(!dominated)ch.push_back(u);}
 return ch;
}
int canon(int w){
 int m=w;for(int j=0;j<5;j++){
  w=(w>>1)|((w&1)<<4);m=min(m,w);int rev=0;
  for(int i=0;i<5;i++)rev|=((w>>i)&1)<<(4-i);
  m=min(m,rev);
 }return m;
}
int mate(int mask){
 int z=0;for(int i=0;i<5;i++)z|=(1^((mask>>((2*i)%5))&1))<<i;return z;
}
int bound(int mask){
 auto&left=paths(mask&3,2);auto&right=paths(mask>>2,3);
 vector<array<Z,2>> lp;for(auto&a:left)lp.push_back({pack(a.m[0]),pack(a.m[1])});
 int least=32;set<U> signs;
 for(auto&b:right){
  array<Z,8> rp;for(int i=0;i<4;i++){rp[i]=pack(transpose(b.m[i]));rp[7-i]=pack(transpose(flip(b.m[i])));}
  for(auto&a:lp){
   U s=0;
   // First sign of each stored path is zero. Remaining signs are in little-endian order.
   // The right path stores signs at positions 1 and 2 as bits 0 and 1.
   for(int l=0;l<2;l++)for(int h=0;h<8;h++)if(hits(a[l],rp[h]))s|=1u<<(8*l+h);
   int n=2*__builtin_popcount(s);least=min(least,n);signs.insert(s);
  }
 }
 cout<<" Dmask "<<mask<<" path antichains "<<left.size()<<"/"<<right.size()<<" worst feasible signs "<<least<<" distinct minimal-path-pair outputs "<<signs.size()<<endl;
 return least;
}
int main(){
 int m;cin>>m;
 while(m--){
  cache.clear();for(int i=0;i<2;i++){int n;cin>>n;single[i].clear();while(n--){R r{};for(U&x:r.m[0]){cin>>x;r.n+=__builtin_popcount(x);}single[i].push_back(r);}}
  int result[32]={};for(int w=0;w<32;w++)if(canon(w)==w)result[w]=bound(w);
  int best=-32,bw=0;for(int w=0;w<32;w++){int v=result[canon(w)]+result[canon(mate(w))]-32;if(v>best){best=v;bw=w;}}
  cout<<" best guaranteed common sign words "<<best<<" at outer D mask "<<bw<<endl;
 }
}
'''
# For sign counts only, the second path's eight words may be indexed by any
# bijection: indices 0..3 have first sign 0 and their complements are 7..4.
cases=[]
for n in [7,11,18,27]:
    a=[minimal(row[h] for orb in tabs[:n] for row in orb) for h in range(2)]
    print("prefix",n,"minimal single-clearance tables",list(map(len,a)),flush=True)
    cases.append(a)
with tempfile.TemporaryDirectory(prefix="spoke-signs-") as tmp:
    p=Path(tmp);(p/"a.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","a.cpp","-o","a"],cwd=p,check=True)
    data=[len(cases)]
    for case in cases:
        for t in case:
            data.append(len(t))
            for m in t:data.extend((m>>(24*i))&((1<<24)-1) for i in range(24))
    try:
        r=subprocess.run(["./a"],cwd=p,input=" ".join(map(str,data)),capture_output=True,text=True,timeout=269,check=True)
        print(r.stdout,end="")
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(),end="")
        print("Time limit; only completed prefixes count.")
```
