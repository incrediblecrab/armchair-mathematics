```python
import itertools as it
import shutil, subprocess, tempfile, time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher

# The prism and Petersen are two cycles joined by a matching. Test whether
# the same spoke certificate works for arbitrary cycle lengths, by closing
# the two transfer families under right multiplication. Independently
# regenerate the lobe tables by assigning vertex colours directly.
start = time.monotonic()
def g6(h):
    return nx.to_graph6_bytes(h, header=False).strip().decode()

def bases():
    exe = shutil.which("geng") or shutil.which("nauty-geng")
    if exe:
        return [s.decode() for n in range(4,15,2) for s in
                subprocess.check_output([exe,"-cq","-d3","-D3",str(n)]).splitlines()]
    result=[]; prev=[((0,1),)*3, ((0,0),(0,1),(1,1))]
    for n in range(4,15,2):
        x,y=n-2,n-1; buckets=defaultdict(list); cur=[]; labels=set()
        def add(es):
            es=tuple(sorted((min(a,b),max(a,b)) for a,b in es))
            if es in labels:return
            labels.add(es); cnt=Counter(es); h=nx.Graph(); h.add_nodes_from(range(n))
            h.add_edges_from((a,b,{"m":m}) for (a,b),m in cnt.items())
            pre={}
            for v,ds in nx.all_pairs_shortest_path_length(h):
                shells=Counter(ds.values())
                pre[v]=(tuple(shells[i] for i in range(len(shells))),
                        tuple(sorted((u==v,e["m"]) for u,e in h[v].items())))
            tag={v:hash((pre[v],tuple(sorted((e["m"],pre[u]) for u,e in h[v].items())))) for v in h}
            nx.set_node_attributes(h,tag,"t")
            k=tuple(sorted(tag.values()))
            if any(GraphMatcher(h,b,node_match=lambda a,b:a["t"]==b["t"],
                                edge_match=lambda a,b:a["m"]==b["m"]).is_isomorphic()
                   for b in buckets[k]):return
            buckets[k].append(h); cur.append(es)
            if len(cnt)==len(es) and all(a!=b for a,b in es):result.append(g6(h))
        for es in prev:
            if n<14:
                for a,b in set(es):
                    rest=list(es);rest.remove((a,b))
                    add(rest+[(a,x),(x,b),(x,y),(y,y)])
                    add(rest+[(a,x),(x,y),(x,y),(y,b)])
            if any(a==b for a,b in es) or len(es)-len(set(es))>2:continue
            for i,j in it.combinations(range(len(es)),2):
                rest=[e for q,e in enumerate(es) if q not in (i,j)]
                if len(set(rest))!=len(rest):continue
                (a,b),(c,d)=es[i],es[j];add(rest+[(a,x),(b,x),(c,y),(d,y),(x,y)])
        prev=cur
    return result

codes=bases()
assert Counter(ord(s[0])-63 for s in codes)=={4:1,6:2,8:5,10:19,12:85,14:509}
h=nx.cycle_graph(16)
h.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
codes.append(g6(h))
for s in """13524 02345 01345 01425 01235 01234
12534 02345 04135 02415 01235 01234
12354 03425 01354 01245 01253 01234
13254 02435 01543 01524 01253 01234
13524 02345 01435 02415 01253 01234
13254 03425 01345 02514 01253 01234
13425 02354 01543 01452 01325 01234""".splitlines():
    rows=s.split();h=nx.Graph();h.add_nodes_from(range(30))
    for v,row in enumerate(rows):
        for i,w in enumerate(map(int,row)):
            h.add_edge(5*v+i,5*v+(i+1)%5);h.add_edge(5*v+i,5*w+rows[w].index(str(v)))
    codes.append(g6(h))

lines=[]; rawroots=0
for s in codes:
    h=nx.from_graph6_bytes(s.encode());cuts=set(nx.articulation_points(h))
    eligible={v for v in h if v not in cuts and not any(h.has_edge(a,b) for a,b in it.combinations(h[v],2))}
    rawroots+=len(eligible)
    if not eligible:continue
    orbits={v:{v} for v in eligible}
    for f in GraphMatcher(h,h).isomorphisms_iter():
        for v in eligible:orbits[v].add(f[v])
    for v in sorted(eligible):
        if v!=min(orbits[v]):continue
        vs=sorted(set(h)-{v});ix={u:i for i,u in enumerate(vs)}
        adj=[sum(1<<ix[y] for y in h[x] if y!=v) for x in vs]
        lines.append(" ".join(map(str,[len(vs),*(ix[u] for u in sorted(h[v])),*adj])))
assert rawroots==5638

dfs=r"""
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
using M=uint32_t;
int n,p[3]; M adj[32],ball[4][32],col[4];
unsigned char tab[615];
M expand(M x){M y=x;while(x){int i=__builtin_ctz(x);x&=x-1;y|=adj[i];}return y;}
void search(M av,std::array<M,4> ban){
 if(!av){
   int k=0,rev=0;
   for(int u:p){
     M b=1u<<u;
     int a=(col[2]&b)?0:(col[2]&adj[u])?1:2;
     int d=(col[3]&b)?0:(col[3]&adj[u])?1:(col[3]&ball[2][u])?2:3;
     int t=!a?11+d:!d?14+a:6*int(bool(col[1]&b))+3*(a-1)+d-1;
     k=17*k+t;rev=17*rev+(t<6?t+6:t<12?t-6:t);
   }
   tab[k/8]|=1u<<(k%8);tab[rev/8]|=1u<<(rev%8);return;
 }
 M one=0,two=0,three=0,four=0;
 for(M d:ban){M ok=av&~d;four|=three&ok;three|=two&ok;two|=one&ok;one|=ok;}
 if(one!=av)return;
 M x=av&~two;if(!x)x=av&~three;if(!x)x=av&~four;if(!x)x=av;
 int u=__builtin_ctz(x);M b=1u<<u;
 for(int c=0;c<4;c++){
   if((ban[c]&b)||(c==1&&!col[0]&&!col[1]))continue;
   auto next=ban;next[c]|=ball[c][u];col[c]|=b;
   search(av^b,next);col[c]^=b;
 }
}
int main(){
 while(scanf("%d%d%d%d",&n,p,p+1,p+2)==4){
  for(int i=0;i<n;i++)if(scanf("%u",adj+i)!=1)return 1;
  for(int i=0;i<n;i++){ball[0][i]=ball[1][i]=expand(1u<<i);
   ball[2][i]=expand(ball[1][i]);ball[3][i]=expand(ball[2][i]);}
  memset(tab,0,sizeof(tab)); search((1u<<n)-1,{});
  fwrite(tab,1,sizeof(tab),stdout);
 }
}
"""
closure=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using M=uint32_t;using R=array<M,17>;using F=vector<R>;
int weight(const R&a){int s=0;for(M x:a)s+=__builtin_popcount(x);return s;}
bool sub(const R&a,const R&b){for(int i=0;i<17;i++)if(a[i]&~b[i])return false;return true;}
bool covers(const F&f,const R&t){for(auto&a:f)if(sub(a,t))return true;return false;}
F reduce(F a){
 sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
 vector<pair<int,int>> idx;for(int i=0;i<int(a.size());i++)idx.emplace_back(weight(a[i]),i);
 sort(idx.begin(),idx.end());
 F out;for(auto [w,i]:idx)if(!covers(out,a[i]))out.push_back(a[i]);
 return out;
}
struct Look{
 M t[3][64]={};
 Look(const R&b){for(int j=0;j<3;j++)for(int x=1;x<(j==2?32:64);x++)
  t[j][x]=t[j][x&(x-1)]|b[6*j+__builtin_ctz(x)];}
 R prod(const R&a) const {R r;for(int i=0;i<17;i++){M x=a[i];r[i]=t[0][x&63]|t[1][x>>6&63]|t[2][x>>12];}return r;}
};
int diag(const R&t){int s=0;for(int i=0;i<17;i++)s+=t[i]>>i&1;return s;}
void stats(const char* label,const F&f){
 int least=18;M common=(1u<<17)-1;
 for(auto&t:f){least=min(least,diag(t));for(int i=0;i<17;i++)if(!(t[i]>>i&1))common&=~(1u<<i);}
 printf("%s %zu matrices, min diagonal %d, common mask %u\n",label,f.size(),least,common);fflush(stdout);
}
int main(){
 int n;if(fread(&n,4,1,stdin)!=1)return 1;F g(n);
 if(fread(g.data(),sizeof(R),n,stdin)!=unsigned(n))return 1;
 vector<Look> L;for(auto&t:g)L.emplace_back(t);
 F work;
 for(auto&l:L)for(auto&a:g)work.push_back(l.prod(a));
 F two=reduce(move(work));stats("length 2:",two);
 F curr=two;int lower=2;
 if(any_of(two.begin(),two.end(),[](auto&t){return !diag(t);})){
   F three;for(auto&l:L)for(auto&a:two)three.push_back(l.prod(a));
   curr=reduce(move(three));lower=3;stats("length 3:",curr);
 }
 // Each member of curr is an actual product; all words encountered
 // contain a member. At a fixed point this second property is inductive.
 for(int pass=0;pass<12;pass++){
   F extra;for(auto&l:L)for(auto&a:curr){
     auto r=l.prod(a);if(!covers(curr,r))extra.push_back(r);
     if(extra.size()>200000)extra=reduce(move(extra));
   }
   if(extra.empty()){
     printf("INDUCTIVE COVER for every length >= %d; %zu right extensions checked\n",lower,curr.size()*g.size());
     stats("fixed point:",curr);return 0;
   }
   extra.insert(extra.end(),curr.begin(),curr.end());curr=reduce(move(extra));
   stats("extended antichain:",curr);
 }
 puts("fixed point not reached");
}
"""
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    for name,text in [("dfs",dfs),("closure",closure)]:
        (path/(name+".cpp")).write_text(text)
        subprocess.run(["c++","-O3","-std=c++17",str(path/(name+".cpp")),"-o",str(path/name)],check=True)
    raw=subprocess.run([str(path/"dfs")],input=("\n".join(lines)+"\n").encode(),
                       stdout=subprocess.PIPE,check=True,timeout=125).stdout
    assert len(raw)==615*len(lines)
    X=np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,615),axis=1,count=4913,
                    bitorder="little").reshape(-1,17,17,17)
    keys=set()
    for p in it.permutations(range(3)):
        y=X.transpose((0,)+tuple(1+j for j in p))
        keys.update(map(bytes,np.packbits(y.reshape(len(y),-1),axis=1,bitorder="little")))
    assert len(keys)==17624
    X=np.unpackbits(np.frombuffer(b"".join(sorted(keys)),np.uint8).reshape(-1,615),
                    axis=1,count=4913,bitorder="little").reshape(-1,17,17,17)
    print("independent direct-colouring enumeration:",len(lines),"root orbits,",
          len(keys),"distinct labelled tables; seconds",round(time.monotonic()-start,1),flush=True)
    R=(1,1,2,3)
    P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
       for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
    E=np.array([[all(a+b>=r for a,b,r in zip(x,y,R)) for y in P] for x in P],np.uint8)
    D=np.array([[not np.any(E[i]&(1-E[j])) for j in range(17)] for i in range(17)],bool)
    print("spoke labels",P[1],P[7],"permitted actual emitting profiles",
          np.flatnonzero(D[1]|D[7]).tolist(),flush=True)
    def matrices(allowed):
        y=X[:,:,:,allowed].max(axis=3)
        f=((D.astype(np.uint8)@y>0).astype(np.uint8)@E)>0
        return {int.from_bytes(b.tobytes(),"little") for b in
                np.packbits(f.reshape(len(y),289),axis=1,bitorder="little")}
    families=[matrices(D[1]|D[7]),matrices(E[1].astype(bool))|matrices(E[7].astype(bool))]
    for name,expected,f in zip(("emitting","receiving"),(138,1279),families):
        mn=[]
        for t in sorted(f,key=lambda z:(z.bit_count(),z)):
            if not any((t&u)==u for u in mn):mn.append(t)
        assert len(mn)==expected
        data=np.array([[(t>>(17*i))&131071 for i in range(17)] for t in mn],dtype="<u4")
        print(name,"distinct transfers",len(f),"minimal",len(mn),flush=True)
        ans=subprocess.run([str(path/"closure")],input=len(mn).to_bytes(4,"little")+data.tobytes(),
                           stdout=subprocess.PIPE,check=True,timeout=105)
        print(ans.stdout.decode(),end="",flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
