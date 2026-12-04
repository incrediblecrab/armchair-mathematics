```python
from pathlib import Path
from itertools import product, permutations
from collections import Counter
import tempfile, subprocess, shutil, base64, zlib
import numpy as np

# Rebuild the census locally: runs need not share a filesystem.
src=r'''
#include <bits/stdc++.h>
using namespace std;
using G=array<unsigned,16>;using A=array<int,16>;using Q=array<int,4>;using E=array<int,2>;
int n;
int lo(unsigned a){return __builtin_ctz(a);}
int pc(unsigned a){return __builtin_popcount(a);}
void flip(G& g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
bool conn(const G& g){unsigned s=1,t=1;while(t){int a=lo(t);t&=t-1;unsigned f=g[a]&~s;s|=f;t|=f;}return pc(s)==n;}
string pack(const G& g,const A& o){string s(1,63+n);int k=0,w=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++){w=2*w+((g[o[i]]>>o[j])&1);if(++k==6){s+=char(63+w);k=w=0;}}
 if(k)s+=char(63+(w<<(6-k)));return s;}
G unpack(const string& s){G g{};int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
 if(((s[1+k/6]-63)>>(5-k%6))&1)flip(g,i,j);return g;}
void cr(const G& g,A c,int nc,string& best){A o{};iota(o.begin(),o.begin()+n,0);
 while(nc<n){array<uint64_t,16> key{};for(int i=0;i<n;i++){key[i]=uint64_t(c[i])<<40;
 for(unsigned t=g[i];t;t&=t-1)key[i]+=uint64_t(1)<<(2*c[lo(t)]);}
 sort(o.begin(),o.begin()+n,[&](int a,int b){return key[a]<key[b];});
 c[o[0]]=0;int last=0;for(int j=1;j<n;j++){last+=key[o[j]]!=key[o[j-1]];c[o[j]]=last;}
 if(last+1==nc)break;nc=last+1;}
 if(nc==n){for(int i=0;i<n;i++)o[c[i]]=i;string s=pack(g,o);if(best.empty()||s<best)best=s;return;}
 A sz{};for(int i=0;i<n;i++)sz[c[i]]++;int s=-1;for(int i=0;i<nc;i++)if(sz[i]>1&&(s<0||sz[i]<sz[s]))s=i;
 unsigned tried=0;for(int i=0;i<n;i++)if(c[i]==s){bool twin=false;for(unsigned t=tried;t;t&=t-1){
 int j=lo(t);if(!((g[i]^g[j])&~((1u<<i)|(1u<<j)))){twin=true;break;}}
 if(twin)continue;tried|=1u<<i;A d=c;for(int j=0;j<n;j++)d[j]+=(c[j]>s||(c[j]==s&&i!=j));cr(g,d,nc+1,best);}}
string canon(const G& g){string s;cr(g,A{},1,s);return s;}
using R=array<uint64_t,4>;
R rect[65536],rows4[256],full4[256];vector<int> words,patterns;
Q digits(int w){Q a{};for(int j=3;j>=0;j--){a[j]=w&3;w>>=2;}return a;}
int normalize(int w){int names[]={-1,-1,-1,-1},next=0,v=0;for(int j=14;j>=0;j-=2){
 int a=w>>j&3;if(names[a]<0)names[a]=next++;v=4*v+names[a];}return v;}
void init(){for(int p=0;p<256;p++){if((normalize(p<<8)>>8)!=p)continue;words.push_back(p);auto a=digits(p);
 for(int e=0;e<256;e++){auto b=digits(e);bool ok=true;for(int j=0;j<4;j++)ok&=a[j]!=b[j];if(!ok)continue;
 full4[p][e/64]|=1ull<<(e%64);int w=p*256+e;if(normalize(w)==w)patterns.push_back(w);}}
 assert(patterns.size()==868);for(int m=0;m<65536;m++){bool ok=true;for(int j=0;j<4;j++)ok&=pc((m>>(4*j))&15)==2;
 if(ok)for(int e=0;e<256;e++){auto b=digits(e);bool yes=true;for(int j=0;j<4;j++)yes&=bool(m&(1<<(4*j+b[j])));
 if(yes)rect[m][e/64]|=1ull<<(e%64);}}}
int port[4],pn[4][2],ord[16],posi[16],col[16],earlier[16],pw;
vector<E> close3[16],close5[16];
void prep(const G& g){vector<array<int,3>> tr;int p=0;
 for(int i=0;i<n;i++){unsigned t=g[i];int a=lo(t);t&=t-1;int b=lo(t);t&=t-1;
 if(t)tr.push_back({a,b,lo(t)});else{port[p]=i;pn[p][0]=a;pn[p++][1]=b;}}
 assert(p==4);unsigned used=0;for(int d=0;d<n;d++){int v=-1;
 if(d<4)v=port[d];else{int best=-1;for(int u=0;u<n;u++)if(!(used>>u&1)){
 int s=8*pc(g[u]&used);for(auto q:tr)if(u==q[0]||u==q[1]||u==q[2]){
 int h=pc(used&((1u<<q[0])|(1u<<q[1])|(1u<<q[2])));s+=h==2?10:h;}
 if(s>best){best=s;v=u;}}}ord[d]=v;posi[v]=d;earlier[d]=used&g[v];used|=1u<<v;close3[d].clear();close5[d].clear();}
 for(auto q:tr){sort(q.begin(),q.end(),[](int a,int b){return posi[a]<posi[b];});close3[posi[q[2]]].push_back({q[0],q[1]});}
 for(int j=0;j<4;j++){int a=pn[j][0],b=pn[j][1];if(posi[a]>posi[b])swap(a,b);close5[posi[b]].push_back({a,1<<(j+1)});}}
template<bool FIVE>bool dfs(int d){if(d==n){if(FIVE)return true;int m=0;for(int j=0;j<4;j++){
 int a=col[pn[j][0]],b=col[pn[j][1]],p=col[port[j]];m|=(a==b?(15&~(a|p)):(a|b))<<(4*j);}
 for(int j=0;j<4;j++)rows4[pw][j]|=rect[m][j];return rows4[pw]==full4[pw];}
 int v=ord[d],dom=d<4?col[v]:(FIVE?31:15);for(unsigned t=earlier[d];t;t&=t-1)dom&=~col[lo(t)];
 for(auto q:close3[d]){int a=col[q[0]],b=col[q[1]];dom&=a==b?~a:(a|b);}
 if(FIVE)for(auto q:close5[d]){int a=col[q[0]],b=q[1];dom&=a==b?~a:(a|b);}
 for(;dom;dom&=dom-1){col[v]=dom&-dom;if(dfs<FIVE>(d+1))return true;}return false;}
int main(){init();ofstream out("rel");int counts[]={0,0,3,28,517,7760};
 for(n=4;n<=14;n+=2){G start{};for(int i=0;i<n;i++)flip(start,i,(i+1)%n);for(int i=0;i<n/2;i++)flip(start,i,i+n/2);
 vector<string> todo{canon(start)};set<string> seen{todo[0]},gad;
 for(size_t h=0;h<todo.size();h++){G g=unpack(todo[h]);vector<E> es;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)
 if(g[a]>>b&1)es.push_back({a,b});for(size_t i=0;i<es.size();i++)for(size_t j=0;j<i;j++){
 auto [a,b]=es[i];auto [c,d]=es[j];if(a==c||a==d||b==c||b==d)continue;G cut=g;flip(cut,a,b);flip(cut,c,d);
 unsigned pp=(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d);
 if(!((cut[a]|cut[b]|cut[c]|cut[d])&pp)&&conn(cut))gad.insert(canon(cut));
 for(int f=0;f<2;f++,swap(c,d)){if(((cut[a]>>c)&1)||((cut[b]>>d)&1))continue;G sw=cut;flip(sw,a,c);flip(sw,b,d);
 if(!conn(sw))continue;string s=canon(sw);if(seen.insert(s).second)todo.push_back(s);}}}
 int keep=0;for(auto& s:gad){prep(unpack(s));for(int v:port)col[v]=1;if(!dfs<true>(0))continue;keep++;
 for(int p:words){pw=p;auto a=digits(p);for(int j=0;j<4;j++)col[port[j]]=1<<a[j];rows4[p]={};dfs<false>(0);}
 out<<s<<' ';for(int k=864;k>=0;k-=4){int nib=0;for(int j=0;j<4;j++){int w=patterns[k+j],e=w%256;
 nib|=int(rows4[w>>8][e/64]>>(e%64)&1)<<j;}out<<"0123456789abcdef"[nib];}out<<'\n';}
 assert(keep==counts[(n-4)/2]);cout<<"census "<<n<<" retained "<<keep<<endl;}}
'''
with tempfile.TemporaryDirectory() as d:
    wd=Path(d); (wd/"c.cpp").write_text(src)
    subprocess.run([shutil.which("g++"),"-O3","-std=c++17","c.cpp","-o","run"],cwd=wd,check=True)
    subprocess.run([str(wd/"run")],cwd=wd,check=True,timeout=195)
    data=[(s,int(h,16)) for s,h in (l.split() for l in (wd/"rel").read_bytes().splitlines())]
def norm(w):
    names={}
    return tuple(names.setdefault(x,len(names)) for x in w)
P=[w for w in product(range(4),repeat=8) if all(w[i]!=w[i+4] for i in range(4)) and norm(w)==w]
I={w:i for i,w in enumerate(P)}
ps=list(permutations(range(4)))
edges=list(permutations(range(4),2)); rev=[edges.index((b,a)) for a,b in edges]
def flat(es):
    return tuple(x for e in es for x in e)
T=sorted({norm(flat(t)) for t in product(edges,repeat=3)})
bits=np.unpackbits(np.frombuffer(b''.join(r.to_bytes(109,'little') for s,r in data),dtype=np.uint8).reshape(-1,109),
                   axis=1,bitorder="little")[:,:868]
freq=np.zeros((len(T),4096),dtype=bool)
weights=1<<np.arange(12,dtype=np.uint16)
for pi in ps:
    ix=[]
    for t in T:
        es=list(zip(t[::2],t[1::2]))
        ix.append([I[norm(tuple((es+[z])[i][0] for i in pi)+tuple((es+[z])[i][1] for i in pi))] for z in edges])
    for j,inds in enumerate(ix):
        ms=bits[:,inds].T.astype(np.uint16)@weights
        freq[j,ms]=True
def mins(vals):
    out=[]
    for a in sorted(set(map(int,vals)),key=int.bit_count):
        if not any((a&b)==b for b in out): out.append(a)
    return tuple(sorted(out))
small=[mins(np.flatnonzero(row)) for row in freq]
print("Three pinned joins:",len(T),"colour orbits;",sum(0 not in a for a in small),
      "extend for EVERY eligible gadget and port order.",flush=True)
print("Universal projection orbit strings and worst-case domain sizes:",
      [(''.join(map(str,t)),min(x.bit_count() for x in a),len(a))
       for t,a in zip(T,small) if 0 not in a],flush=True)

# Pair two copies on their remaining unpinned join.  Test their worst possible
# extension domains, independently over every gadget and every port order.
def change(m,pi,reverse=False):
    v=0
    for j,(a,b) in enumerate(edges):
        if m>>j&1:
            xy=(pi[b],pi[a]) if reverse else (pi[a],pi[b])
            v|=1<<edges.index(xy)
    return v
type_ids={}; fs=[]; ids=[]
for tt in product(edges,repeat=3):
    s=flat(tt);t=norm(s);pi=next(p for p in ps if all(p[x]==y for x,y in zip(t,s)))
    f=tuple(sorted(change(m,pi) for m in small[T.index(t)]))
    if f not in type_ids: type_ids[f]=len(fs);fs.append(f)
    ids.append(type_ids[f])
reversed_fs=[tuple(change(m,range(4),True) for m in f) for f in fs]
good=np.array([[all(a&b for a in f for b in h) for h in reversed_fs] for f in fs],dtype=bool)
ids=np.array(ids); B=good[ids[:,None],ids]
print("Universally joinable labelled triple pairs:",int(B.sum()),"of",B.size,flush=True)
if B.any():
    # In K5 leave vertex 4 as centre. Leave edges 01 and 23 unpinned.
    # Enumerate shared assignments to 02,03,12,13 and a fixed state at 4.
    grid=np.array(list(product(range(12),repeat=4)),dtype=np.int32).T
    a,b,c,d=grid; rr=np.array(rev)
    univers=[]
    for i,w in enumerate(P):
        s=[edges.index((w[j+4],w[j])) for j in range(4)]
        left=B[144*s[0]+12*a+b,144*s[1]+12*c+d]
        right=B[144*s[2]+12*rr[a]+rr[c],144*s[3]+12*rr[b]+rr[d]]
        if (left&right).any(): univers.append(i)
    mask=0
    for k in univers:
        w=P[k]
        for pi in ps:mask|=1<<I[norm(tuple(w[j] for j in pi)+tuple(w[j+4] for j in pi))]
    fail=[s for s,r in data if not r&mask]
    print("Fixed-pair centre states",len(univers),"including alternative pairings",mask.bit_count(),
          "centre gadgets not covered",len(fail),"examples",fail[:15],flush=True)

# Portable, compact summary for designing a less restrictive two-pin transfer.
# For each of the seven inequivalent pairs of pins give all inclusion-minimal
# 12x12 completion matrices (all input gadgets and orders).
T2=sorted({norm(flat(t)) for t in product(edges,repeat=2)})
for t in T2:
    es=list(zip(t[::2],t[1::2])); matrices=set()
    for pi in ps:
        ix=[I[norm(tuple(q[i][0] for i in pi)+tuple(q[i][1] for i in pi))]
            for u,v in product(edges,repeat=2) for q in [es+[u,v]]]
        packed=np.packbits(bits[:,ix],axis=1,bitorder="little")
        matrices.update(int.from_bytes(x,'little') for x in set(map(bytes,packed)))
    mm=mins(matrices)
    print("Two-pin",''.join(map(str,t)),"distinct",len(matrices),"minima",len(mm),
          "min size",min(x.bit_count() for x in mm),
          "min projection row/column counts",
          (min(len({j//12 for j in range(144) if x>>j&1}) for x in mm),
           min(len({j%12 for j in range(144) if x>>j&1}) for x in mm)),flush=True)
```
