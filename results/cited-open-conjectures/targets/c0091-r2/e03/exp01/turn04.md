```python
from pathlib import Path
from itertools import product, permutations, combinations
from collections import Counter
import tempfile, subprocess, shutil, random, zlib, base64
import networkx as nx
from pysat.solvers import Solver

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using G=array<unsigned,16>; using A=array<int,16>; using E=array<int,2>;
using Row=array<uint64_t,4>;
int n;
int pc(unsigned a){return __builtin_popcount(a);}
int lo(unsigned a){return __builtin_ctz(a);}
void flip(G& g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
bool connected(const G& g){
    unsigned seen=1,t=1;
    while(t){int i=lo(t);t&=t-1;unsigned a=g[i]&~seen;seen|=a;t|=a;}
    return pc(seen)==n;
}
string encode(const G& g,const A& o){
    string s(1,char(63+n));int k=0,w=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
        w=2*w+((g[o[i]]>>o[j])&1);if(++k==6){s+=char(63+w);k=w=0;}
    }
    if(k)s+=char(63+(w<<(6-k)));return s;
}
G decode(const string& s){
    G g{};int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
        if(((s[1+k/6]-63)>>(5-k%6))&1)flip(g,i,j);
    return g;
}
void canon_rec(const G& g,A c,int nc,string& best){
    A o{};for(int i=0;i<n;i++)o[i]=i;
    while(nc<n){
        array<uint64_t,16> key{};
        for(int i=0;i<n;i++){
            key[i]=uint64_t(c[i])<<40;
            for(unsigned t=g[i];t;t&=t-1)key[i]+=uint64_t(1)<<(2*c[lo(t)]);
        }
        sort(o.begin(),o.begin()+n,[&](int a,int b){return key[a]<key[b];});
        c[o[0]]=0;int last=0;
        for(int j=1;j<n;j++){last+=key[o[j]]!=key[o[j-1]];c[o[j]]=last;}
        if(last+1==nc)break;nc=last+1;
    }
    if(nc==n){
        for(int i=0;i<n;i++)o[c[i]]=i;
        string s=encode(g,o);if(best.empty()||s<best)best=s;return;
    }
    A size{};for(int i=0;i<n;i++)size[c[i]]++;
    int s=-1;
    for(int i=0;i<nc;i++)if(size[i]>1&&(s<0||size[i]<size[s]))s=i;
    unsigned tried=0;
    for(int i=0;i<n;i++)if(c[i]==s){
        bool twin=false;
        for(unsigned t=tried;t;t&=t-1){int j=lo(t);
            if(!((g[i]^g[j])&~((1u<<i)|(1u<<j)))){twin=true;break;}
        }
        if(twin)continue;tried|=1u<<i;A d=c;
        for(int j=0;j<n;j++)d[j]+=(c[j]>s||(c[j]==s&&j!=i));
        canon_rec(g,d,nc+1,best);
    }
}
string canon(const G& g){string s;canon_rec(g,A{},1,s);return s;}
vector<E> edges(const G& g){
    vector<E> es;
    for(int i=0;i<n;i++)for(unsigned t=g[i]&~((2u<<i)-1);t;t&=t-1)es.push_back({i,lo(t)});
    return es;
}
using Quad=array<int,4>;
vector<int> words,patterns;
Row products4[65536],full4[256],rows4[256];
int port[4],pn[4][2],ord[16],posi[16],col[16],earlier[16],prow;
vector<E> constraints[16],ends5[16];
Quad unpack(int w){
    Quad q{};for(int j=3;j>=0;j--){q[j]=w&3;w>>=2;}return q;
}
int norm(int w){
    int names[4]={-1,-1,-1,-1},next=0,v=0;
    for(int j=14;j>=0;j-=2){int c=(w>>j)&3;if(names[c]<0)names[c]=next++;v=4*v+names[c];}
    return v;
}
void init(){
    for(int p=0;p<256;p++){
        auto a=unpack(p);if((norm(p<<8)>>8)!=p)continue;
        words.push_back(p);
        for(int e=0;e<256;e++){
            auto b=unpack(e);bool ok=true;
            for(int j=0;j<4;j++)if(a[j]==b[j])ok=false;
            if(!ok)continue;
            full4[p][e/64]|=uint64_t(1)<<(e%64);
            int w=256*p+e;if(norm(w)==w)patterns.push_back(w);
        }
    }
    assert(patterns.size()==868&&words.size()==15);
    for(int m=0;m<65536;m++){
        bool valid=true;for(int j=0;j<4;j++)if(pc((m>>(4*j))&15)!=2)valid=false;
        if(!valid)continue;
        for(int e=0;e<256;e++){
            auto b=unpack(e);bool ok=true;
            for(int j=0;j<4;j++)if(!(m&(1<<(4*j+b[j]))))ok=false;
            if(ok)products4[m][e/64]|=uint64_t(1)<<(e%64);
        }
    }
}
void prepare(const G& g){
    int p=0;vector<array<int,3>> tr;
    for(int i=0;i<n;i++){
        unsigned a=g[i];int x=lo(a);a&=a-1;int y=lo(a);a&=a-1;
        if(!a){port[p]=i;pn[p][0]=x;pn[p][1]=y;p++;}else tr.push_back({x,y,lo(a)});
    }
    assert(p==4);unsigned used=0;
    for(int d=0;d<n;d++){
        int v=-1;
        if(d<4)v=port[d];else{
            int best=-1;
            for(int u=0;u<n;u++)if(!(used>>u&1)){
                int score=8*pc(g[u]&used);
                for(auto q:tr)if(u==q[0]||u==q[1]||u==q[2]){
                    int done=pc(used&((1u<<q[0])|(1u<<q[1])|(1u<<q[2])));
                    score+=done==2?10:done;
                }
                if(score>best){best=score;v=u;}
            }
        }
        ord[d]=v;posi[v]=d;earlier[d]=g[v]&used;used|=1u<<v;
        constraints[d].clear();ends5[d].clear();
    }
    for(auto q:tr){
        sort(q.begin(),q.end(),[](int a,int b){return posi[a]<posi[b];});
        constraints[posi[q[2]]].push_back({q[0],q[1]});
    }
    for(int j=0;j<4;j++){
        int a=pn[j][0],b=pn[j][1];if(posi[a]>posi[b])swap(a,b);
        ends5[posi[b]].push_back({a,1<<(j+1)});
    }
}
template<bool FIVE> bool search_col(int d){
    if(d==n){
        if(FIVE)return true;
        int m=0;
        for(int j=0;j<4;j++){
            int a=col[pn[j][0]],b=col[pn[j][1]],p=col[port[j]];
            m|=(a==b?(15&~(a|p)):(a|b))<<(4*j);
        }
        Row& r=rows4[prow];for(int j=0;j<4;j++)r[j]|=products4[m][j];
        return r==full4[prow];
    }
    int v=ord[d],dom=d<4?col[v]:(FIVE?31:15);
    for(unsigned t=earlier[d];t;t&=t-1)dom&=~col[lo(t)];
    for(auto q:constraints[d]){int a=col[q[0]],b=col[q[1]];dom&=a==b?~a:(a|b);}
    if(FIVE)for(auto q:ends5[d]){int a=col[q[0]],b=q[1];dom&=a==b?~a:(a|b);}
    for(;dom;dom&=dom-1){col[v]=dom&-dom;if(search_col<FIVE>(d+1))return true;}
    return false;
}
string five(){
    for(int v:port)col[v]=1;if(!search_col<true>(0))return "";
    string s;for(int i=0;i<n;i++)s+=char('0'+lo(col[i]));return s;
}
string four(){
    for(int w:words){
        prow=w;auto a=unpack(w);for(int j=0;j<4;j++)col[port[j]]=1<<a[j];
        rows4[w]={};search_col<false>(0);
    }
    string out;
    for(int k=864;k>=0;k-=4){
        int nib=0;
        for(int j=0;j<4;j++){int w=patterns[k+j],e=w%256;
            if((rows4[w>>8][e/64]>>(e%64))&1)nib|=1<<j;}
        out+="0123456789abcdef"[nib];
    }
    return out;
}
int main(){
    init();ofstream out("data");int expected[]={1,2,5,19,85,509},expectgood[]={0,0,3,28,517,7760};
    for(n=4;n<=14;n+=2){
        G first{};for(int i=0;i<n;i++)flip(first,i,(i+1)%n);
        for(int i=0;i<n/2;i++)flip(first,i,i+n/2);
        vector<string> todo{canon(first)};set<string> seen{todo[0]},gad;
        for(size_t h=0;h<todo.size();h++){
            G g=decode(todo[h]);auto ed=edges(g);
            for(size_t i=0;i<ed.size();i++)for(size_t j=0;j<i;j++){
                auto [a,b]=ed[i];auto [c,d]=ed[j];if(a==c||a==d||b==c||b==d)continue;
                G cut=g;flip(cut,a,b);flip(cut,c,d);unsigned pp=(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d);
                if(!((cut[a]|cut[b]|cut[c]|cut[d])&pp)&&connected(cut))gad.insert(canon(cut));
                for(int f=0;f<2;f++,swap(c,d)){
                    if(((cut[a]>>c)&1)||((cut[b]>>d)&1))continue;
                    G sw=cut;flip(sw,a,c);flip(sw,b,d);if(!connected(sw))continue;
                    string s=canon(sw);if(seen.insert(s).second)todo.push_back(s);
                }
            }
        }
        assert(todo.size()==expected[(n-4)/2]);int keep=0;
        for(const string& s:gad){
            prepare(decode(s));string w=five();if(w.empty())continue;
            keep++;out<<s<<" "<<w<<" "<<four()<<"\n";
        }
        assert(keep==expectgood[(n-4)/2]);
        cout<<"n "<<n<<" cubic "<<todo.size()<<" independent cuts "<<gad.size()<<" good "<<keep<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="kp_") as d:
    wd=Path(d)
    (wd/"c.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17","c.cpp","-o","run"],cwd=wd,check=True)
    subprocess.run([str(wd/"run")],cwd=wd,check=True,timeout=245)
    rows=[(s,w,int(h,16)) for s,w,h in (l.split() for l in (wd/"data").read_bytes().splitlines())]

def canon(w):
    m={}
    return tuple(m.setdefault(x,len(m)) for x in w)
P=[w for w in product(range(4),repeat=8) if all(w[j]!=w[4+j] for j in range(4)) and canon(w)==w]
I={w:k for k,w in enumerate(P)}
assert len(I)==868
ALL=(1<<868)-1
for n in (8,10,12,14):
    rr=[r for s,w,r in rows if s[0]-63==n]
    print(n,"distinct ordered",len(set(rr)),"sizes",min(map(int.bit_count,rr)),max(map(int.bit_count,rr)),flush=True)
for s,w,r in rows:
    if s[0]-63!=8: break
    g=nx.from_graph6_bytes(s); p=[v for v in sorted(g) if g.degree(v)==2]
    found=set()
    for c in product(range(4),repeat=8):
        if canon(c)!=c or any(c[u]==c[v] for u,v in g.edges): continue
        if any(len({c[v] for v in g[u]})!=2 for u in g if u not in p): continue
        opts=[[e for e in range(4) if e!=c[u] and len({e,*(c[v] for v in g[u])})==2] for u in p]
        for e in product(*opts): found.add(I[canon(tuple(c[v] for v in p)+e)])
    assert r==sum(1<<j for j in found)
perms=list(permutations(range(4)))
maps=[[I[canon(tuple(w[j] for j in pi)+tuple(w[j+4] for j in pi))] for w in P] for pi in perms]
def orbit(r):
    bits=[j for j in range(868) if r>>j&1]
    return {sum(1<<mp[j] for j in bits) for mp in maps}
def intersect(ms):
    x=ALL
    for m in ms: x&=m
    return x
seen=set(); mins=[]; reps=[]; orbs=[]
for s,w,r in sorted(rows,key=lambda a:(a[2].bit_count(),a[0])):
    if r in seen: continue
    seen.add(r)
    if any((m&r)==m for m in mins): continue
    o=orbit(r); assert not o.intersection(mins)
    mins.extend(sorted(o)); orbs.append(sorted(o)); reps.append((s,w,r))
common=intersect(mins)
print("Minimal orbits",len(reps),"ordered minima",len(mins),"common size",common.bit_count(),flush=True)
print("Minimum representatives (graph6, relation size):",
      [(s.decode(),r.bit_count()) for s,w,r in reps] if len(reps)<100 else
      base64.b85encode(zlib.compress(b'\n'.join(s for s,w,r in reps),9)).decode(),flush=True)
print("Common words:",["".join(map(str,P[j])) for j in range(868) if common>>j&1][:100],flush=True)

# Encode local forbidden equality partitions on shared oriented-edge colours.
V=range(5)
dirs=[(i,j) for i in V for j in V if i!=j]
X={d:tuple(range(4*k+1,4*k+5)) for k,d in enumerate(dirs)}
base=[]
for x in X.values():
    base.append(list(x)); base.extend([-a,-b] for a,b in combinations(x,2))
for i,j in combinations(V,2):
    base.extend([-a,-b] for a,b in zip(X[i,j],X[j,i]))
base.extend([[X[0,1][0]],[X[1,0][1]]])
eq={}; nv=80
neg=[[] for i in V]; scopes=[]
for i in V:
    ds=[(i,j) for j in V if j!=i]+[(j,i) for j in V if j!=i]
    scopes.append(ds)
    et={}
    for a,b in combinations(range(8),2):
        u,v=sorted((ds[a],ds[b]))
        if (u,v) not in eq:
            nv+=1; eq[u,v]=nv
            for y,z in zip(X[u],X[v]):
                base.extend([[-y,-z,nv],[-nv,-y,z]])
        et[a,b]=eq[u,v]
    for w in P:
        first={}; clause=[]
        for j,c in enumerate(w):
            if c in first: clause.append(-et[first[c],j])
            else:
                clause.extend(et[k,j] for k in first.values())
                first[c]=j
        neg[i].append(clause)
def assembly(ms):
    if any(not m for m in ms):return None
    with Solver(name="m22",bootstrap_with=base) as sol:
        for i,m in enumerate(ms):
            for j in range(868):
                if not(m>>j&1): sol.add_clause(neg[i][j])
        if not sol.solve(): return None
        true=set(v for v in sol.get_model() if v>0)
    colors={d:next(c for c,l in enumerate(x) if l in true) for d,x in X.items()}
    for i,ds in enumerate(scopes):
        assert ms[i]>>I[canon(tuple(colors[d] for d in ds))]&1
    return ["".join(str(colors[i,j]) for j in V if i!=j) for i in V]
univ=assembly([common]*5)
print("Universal common-relation K5 assignment (rows in increasing neighbour order):",univ,flush=True)
if not univ:
    core=[intersect(o) for o in orbs]
    passed=[assembly([c]*5) is not None for c in core]
    print("Repeated type, all port orders certified by permutation-core witness:",sum(passed),"/",len(core),
          "distinct core sizes",sorted(Counter(c.bit_count() for c in core).items()),flush=True)
    rng=random.Random(4951)
    rejection=None; tested=0
    for inds in [(k,)*5 for k in range(len(reps))]+[tuple(rng.randrange(len(reps)) for i in V) for _ in range(50)]:
        ms=[rng.choice(orbs[k]) for k in inds]; tested+=1
        if assembly(ms) is None:
            rejection=[(reps[k][0].decode(),hex(m)) for k,m in zip(inds,ms)];break
    print("Individual repeated/mixed assemblies checked:",tested,"first rejecting instance:",rejection,flush=True)
```
