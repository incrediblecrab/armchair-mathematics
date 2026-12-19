```python
import itertools as it, shutil, subprocess, tempfile, time
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

start=time.monotonic()
def code(h): return nx.to_graph6_bytes(h,header=False).strip().decode()
def bases():
    exe=shutil.which("geng") or shutil.which("nauty-geng")
    if exe:return [s.decode() for n in range(4,15,2) for s in subprocess.check_output(
        [exe,"-cq","-d3","-D3",str(n)]).splitlines()]
    result=[];prev=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in range(4,15,2):
        x,y=n-2,n-1;buck=defaultdict(list);cur=[];labels=set()
        def add(es):
            es=tuple(sorted((min(a,b),max(a,b)) for a,b in es))
            if es in labels:return
            labels.add(es);cnt=Counter(es);h=nx.Graph();h.add_nodes_from(range(n))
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
                   for b in buck[k]):return
            buck[k].append(h);cur.append(es)
            if len(cnt)==len(es) and all(a!=b for a,b in es):result.append(code(h))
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
h=nx.cycle_graph(16);h.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
codes.append(code(h))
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
    codes.append(code(h))
lines=[];meta=[]
for s in codes:
    h=nx.from_graph6_bytes(s.encode());cuts=set(nx.articulation_points(h))
    for v in h:
        ps=sorted(h[v])
        if v in cuts or any(h.has_edge(a,b) for a,b in it.combinations(ps,2)):continue
        vs=sorted(set(h)-{v});ix={u:i for i,u in enumerate(vs)}
        adj=[sum(1<<ix[y] for y in h[x] if y!=v) for x in vs]
        cy=[] if len(h)!=30 else [sum(1<<ix[u] for u in range(k,k+5))
                                  for k in range(0,30,5) if v not in range(k,k+5)]
        meta.append((s,v));lines.append(" ".join(map(str,[len(vs),*(ix[u] for u in ps),*adj,len(cy),*cy])))
assert len(meta)==5638
src=r"""
#include <cstdint>
#include <cstdio>
#include <cstring>
using M=uint32_t;
int n,p[3],nc;M full,nb[32],n2[32],n3[32],cy[8],ports;unsigned char tab[615];
M lo(M x){return x&-x;} int ix(M x){return __builtin_ctz(x);}
M nxt(M s){M out=0;while(s){M v=lo(s);s-=v;out|=nb[ix(v)];}return out;}
void color(M A,M B){
 for(int j=0;j<nc;j++)if(!(cy[j]&(A|B)))return;
 M U=full&~(A|B),un=U,ones=0,f[3];int nf=0,a[3],b[3];
 while(un){M x=lo(un),cc=0;bool odd=false;
  while(x){M y=nxt(x);if(x&y)return;if(odd)ones|=x;cc|=x;x=y&U&~cc;odd=!odd;}
  un&=~cc;if(cc&ports)f[nf++]=cc&ports;}
 for(int j=0;j<3;j++){int u=p[j];M x=1u<<u;
  a[j]=(A&x)?0:(A&nb[u])?1:2;b[j]=(B&x)?0:(B&nb[u])?1:(B&n2[u])?2:3;}
 for(int m=0;m<(1<<nf);m++){M z=ones;for(int j=0;j<nf;j++)if(m&(1<<j))z^=f[j];int t=0;
  for(int j=0;j<3;j++)t=17*t+(!a[j]?11+b[j]:!b[j]?14+a[j]:
                     6*int((z>>p[j])&1u)+3*(a[j]-1)+b[j]-1);
  tab[t/8]|=1u<<(t%8);}
}
void as(M A,M av,M B){color(A,B);while(av){M v=lo(av);av-=v;as(A|v,av&~n2[ix(v)],B);}}
void bs(M B,M av){as(0,full&~B,B);while(av){M v=lo(av);av-=v;bs(B|v,av&~n3[ix(v)]);}}
int main(){while(scanf("%d%d%d%d",&n,p,p+1,p+2)==4){
 full=(1u<<n)-1;ports=(1u<<p[0])|(1u<<p[1])|(1u<<p[2]);
 for(int i=0;i<n;i++)if(scanf("%u",nb+i)!=1)return 1;
 if(scanf("%d",&nc)!=1)return 1;for(int i=0;i<nc;i++)if(scanf("%u",cy+i)!=1)return 1;
 for(int i=0;i<n;i++){n2[i]=nb[i]|nxt(nb[i])|(1u<<i);n3[i]=n2[i]|nxt(n2[i]);}
 memset(tab,0,sizeof(tab));bs(0,full);fwrite(tab,1,sizeof(tab),stdout);}}
"""
# For each spoke impose a SET of possible emitting profiles rather than
# a single profile. The receiver knows the realized profile. No common
# diagonal anchor is required: find the minimum trace over all products
# of five actual transfers by splitting 2+3 and minimizing by containment.
semigroup=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using M=uint32_t;using R=array<M,17>;using Family=vector<R>;
int sizeR(const R&a){int n=0;for(M x:a)n+=__builtin_popcount(x);return n;}
bool sub(const R&a,const R&b){for(int i=0;i<17;i++)if(a[i]&~b[i])return false;return true;}
Family reduce(Family &v){
 sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
 vector<pair<int,int>> ids;for(int i=0;i<int(v.size());i++)ids.emplace_back(sizeR(v[i]),i);
 sort(ids.begin(),ids.end());Family out;
 for(auto [s,i]:ids){bool found=false;for(auto &u:out)if(sub(u,v[i])){found=true;break;}
  if(!found)out.push_back(v[i]);}
 return out;
}
struct Look{
 M a[3][64]={};
 Look(const R&b){for(int g=0;g<3;g++)for(int x=1;x<(g==2?32:64);x++)
  a[g][x]=a[g][x&(x-1)]|b[6*g+__builtin_ctz(x)];}
 R prod(const R&t){R r;for(int i=0;i<17;i++){M x=t[i];r[i]=a[0][x&63]|a[1][x>>6&63]|a[2][x>>12];}return r;}
};
Family mul(const Family &a,const Family&b){
 Family v;
 for(const R&m:b){Look l(m);for(const R&t:a){R r=l.prod(t);
  if(r==R{})return Family(1,R{});
  v.push_back(r);}
  if(v.size()>1800000)v=reduce(v);
 }
 return reduce(v);
}
int main(){
 uint32_t ns;if(fread(&ns,4,1,stdin)!=1)return 1;
 vector<Family> fs(ns);for(auto &f:fs){uint32_t n;if(fread(&n,4,1,stdin)!=1)return 1;
  f.resize(n);if(fread(f.data(),sizeof(R),n,stdin)!=n)return 1;}
 uint32_t w[5];while(fread(w,4,5,stdin)==5){
  auto a=mul(fs[w[0]],fs[w[1]]),b=mul(fs[w[2]],fs[w[3]]);
  auto c=mul(b,fs[w[4]]);
  int worst=18;for(auto &r:c){R tr{};for(int i=0;i<17;i++){M x=r[i];while(x){int j=__builtin_ctz(x);x&=x-1;tr[j]|=1<<i;}}
   for(auto &t:a){int hit=0;for(int i=0;i<17;i++)hit+=bool(t[i]&tr[i]);worst=min(worst,hit);if(!worst)break;}
   if(!worst)break;}
  printf("%zu %zu %zu %d\n",a.size(),b.size(),c.size(),worst);fflush(stdout);
 }
}
"""
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    for name,text in [("t",src),("prod",semigroup)]:
        (path/(name+".cpp")).write_text(text)
        subprocess.run(["c++","-O3","-std=c++17",str(path/(name+".cpp")),"-o",str(path/name)],check=True)
    raw=subprocess.run([str(path/"t")],input=("\n".join(lines)+"\n").encode(),stdout=subprocess.PIPE,check=True).stdout
    assert len(raw)==615*len(meta)
    x=np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,615),axis=1,count=4913,
                    bitorder="little").reshape(-1,17,17,17)
    key=set()
    for p in it.permutations(range(3)):
        block=x.transpose((0,)+tuple(1+j for j in p))
        key.update(map(bytes,np.packbits(block.reshape(len(x),-1),axis=1,bitorder="little")))
    assert len(key)==17624
    X=np.unpackbits(np.frombuffer(b"".join(sorted(key)),np.uint8).reshape(-1,615),axis=1,count=4913,
                    bitorder="little").reshape(-1,17,17,17)
    R=(1,1,2,3)
    P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
       for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
    E=np.array([[all(a+b>=r for a,b,r in zip(x,y,R)) for y in P] for x in P],np.uint8)
    D=np.array([[not np.any(E[i]&(1-E[j])) for j in range(17)] for i in range(17)],np.uint8)
    def mini(v):
        out=[]
        for t in sorted(set(v),key=lambda t:(t.bit_count(),t)):
            if not any((t&u)==u for u in out):out.append(t)
        return out
    powers=1<<np.arange(17,dtype=np.uint32)
    M=X@powers
    from functools import lru_cache
    @lru_cache(None)
    def fam(mask):
        y=((M&mask)!=0).astype(np.uint8)
        f=((D@y>0).astype(np.uint8)@E)>0
        packed=np.packbits(f.reshape(len(y),-1),axis=1,bitorder="little")
        return mini(int.from_bytes(b.tobytes(),"little") for b in packed)
    @lru_cache(None)
    def side(req):
        emit=sum(1<<j for j in range(17) if any(D[p,j] for p in req))
        return fam(emit),mini(t for p in req for t in fam(sum(1<<int(j) for j in np.flatnonzero(E[p]))))
    def query(fs,words):
        data=len(fs).to_bytes(4,"little")
        for f in fs:
            r=np.array([[(t>>(17*i))&131071 for i in range(17)] for t in f],dtype="<u4")
            data+=len(r).to_bytes(4,"little")+r.tobytes()
        data+=np.array(words,dtype="<u4").tobytes()
        out=subprocess.run([str(path/"prod")],input=data,stdout=subprocess.PIPE,check=True,timeout=40).stdout
        return [tuple(map(int,s.split())) for s in out.splitlines()]
    labels=[(1,7),(0,6),(3,9),(2,8),(4,10),(1,7,13),(3,9,16),(1,7,14),
            (0,9),(1,9),(0,7),(1,6),(1,),(3,),(13,),(1,13),(0,13),(3,13)]
    result={}
    for req in labels:
        a,b=side(req)
        v=query([a,b],[[0]*5,[1]*5])
        result[req]=v
        print("spoke minimal profiles",req,"emitter/receiver generators",len(a),len(b),
              "2-product count, 2-product count, 3-product count, minimum closed states",v,flush=True)
        if all(r[-1]>0 for r in v):
            print("ALL PETERSEN MIXTURES CERTIFIED by a constant spoke alphabet",req,flush=True)
            break
        if time.monotonic()-start>160:break
    else:
        print("no constant alphabet among these candidates")
    # A two-colour alternating spoke alphabet may be better on an odd
    # cycle. Integer i on the inner pentagon corresponds to outer 2*i.
    effective=[q for q in result if side(q)[0]!=[0] and side(q)[1]!=[0]]
    ts=0
    for a,b in it.combinations(effective,2):
        if time.monotonic()-start>220:break
        if result[a][0][-1]==result[b][0][-1]==0 and result[a][1][-1]==result[b][1][-1]==0:continue
        fs=[*side(a),*side(b)]
        outer=[(0,0,0,0,1),(0,0,0,1,1),(0,0,1,0,1),(0,0,1,1,1),(0,1,0,1,1),(0,1,1,1,1)]
        words=[s for w in outer for s in [[2*j for j in w],[1+2*w[(2*i)%5] for i in range(5)]]]
        rr=query(fs,words);ts+=1
        for i,w in enumerate(outer):
            if rr[2*i][-1] and rr[2*i+1][-1]:
                print("ALL PETERSEN MIXTURES CERTIFIED: alphabets",a,b,"outer spoke order",w,
                      "product checks",rr[2*i:2*i+2],flush=True)
                break
        else:continue
        break
    print("mixed alphabet pairs checked",ts,"elapsed",round(time.monotonic()-start,1))
```
