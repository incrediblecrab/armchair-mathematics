```python
import base64, itertools as it, shutil, subprocess, tempfile, time, zlib
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher

start=time.monotonic()
R=(1,1,2,3)
P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
   for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
E=np.array([[all(a+b>=r for a,b,r in zip(x,y,R)) for y in P] for x in P],np.uint8)
D=np.array([[not np.any(E[i] & (1-E[j])) for j in range(17)] for i in range(17)],np.uint8)

def g6(h):return nx.to_graph6_bytes(h,header=False).strip().decode()
def bases():
    geng=shutil.which("geng") or shutil.which("nauty-geng")
    if geng:
        return [s.decode() for n in range(4,15,2) for s in
                subprocess.check_output([geng,"-cq","-d3","-D3",str(n)]).splitlines()]
    out=[];prev=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in range(4,15,2):
        x,y=n-2,n-1;buckets,cur,labels=defaultdict(list),[],set()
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
            key=tuple(sorted(tag.values()))
            if any(GraphMatcher(h,b,node_match=lambda a,b:a["t"]==b["t"],
                                edge_match=lambda a,b:a["m"]==b["m"]).is_isomorphic()
                   for b in buckets[key]):return
            buckets[key].append(h);cur.append(es)
            if len(cnt)==len(es) and all(a!=b for a,b in es):out.append(g6(h))
        for es in prev:
            if n<14:
                for a,b in set(es):
                    rest=list(es);rest.remove((a,b))
                    add(rest+[(a,x),(x,b),(x,y),(y,y)])
                    add(rest+[(a,x),(x,y),(x,y),(y,b)])
            if any(a==b for a,b in es) or len(es)-len(set(es))>2:continue
            seen=set()
            for i,j in it.combinations(range(len(es)),2):
                k=es[i],es[j]
                if k in seen:continue
                seen.add(k);rest=[e for q,e in enumerate(es) if q not in (i,j)]
                if len(set(rest))!=len(rest):continue
                (a,b),(c,d)=k;add(rest+[(a,x),(b,x),(c,y),(d,y),(x,y)])
        prev=cur
    return out

codes=bases()
assert Counter(ord(s[0])-63 for s in codes)=={4:1,6:2,8:5,10:19,12:85,14:509}
rim=nx.cycle_graph(16)
rim.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
codes.append(g6(rim))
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
            h.add_edge(5*v+i,5*v+(i+1)%5)
            h.add_edge(5*v+i,5*w+rows[w].index(str(v)))
    codes.append(g6(h))
meta=[];lines=[]
for code in codes:
    h=nx.from_graph6_bytes(code.encode());cuts=set(nx.articulation_points(h))
    for v in h:
        ps=sorted(h[v])
        if v in cuts or any(h.has_edge(a,b) for a,b in it.combinations(ps,2)):continue
        rem=sorted(set(h)-{v});ix={u:i for i,u in enumerate(rem)}
        adj=[sum(1<<ix[y] for y in h[x] if y!=v) for x in rem]
        odd=[] if len(h)!=30 else [sum(1<<ix[u] for u in range(k,k+5))
                                   for k in range(0,30,5) if v not in range(k,k+5)]
        meta.append((code,v))
        lines.append(" ".join(map(str,[len(rem),*(ix[u] for u in ps),*adj,len(odd),*odd])))
src=r"""
#include <cstdint>
#include <cstdio>
#include <cstring>
using M=uint32_t;
int n,p[3],nc; M full,nb[32],n2[32],n3[32],cy[8],ports;
unsigned char tab[615];
M lo(M x){return x&-x;}
int ix(M x){return __builtin_ctz(x);}
M nxt(M s){M out=0;while(s){M v=lo(s);s-=v;out|=nb[ix(v)];}return out;}
void color(M A,M B){
  for(int j=0;j<nc;j++)if(!(cy[j]&(A|B)))return;
  M U=full&~(A|B),un=U,ones=0,f[3];int nf=0,a[3],b[3];
  while(un){
    M x=lo(un),cc=0;bool odd=false;
    while(x){M y=nxt(x);if(x&y)return;if(odd)ones|=x;cc|=x;x=y&U&~cc;odd=!odd;}
    un&=~cc;if(cc&ports)f[nf++]=cc&ports;
  }
  for(int j=0;j<3;j++){
    int u=p[j];M x=1u<<u;
    a[j]=(A&x)?0:(A&nb[u])?1:2;b[j]=(B&x)?0:(B&nb[u])?1:(B&n2[u])?2:3;
  }
  for(int m=0;m<(1<<nf);m++){
    M z=ones;for(int j=0;j<nf;j++)if(m&(1<<j))z^=f[j];int t=0;
    for(int j=0;j<3;j++)t=17*t+(!a[j]?11+b[j]:!b[j]?14+a[j]:
                       6*int((z>>p[j])&1u)+3*(a[j]-1)+b[j]-1);
    tab[t/8]|=1u<<(t%8);
  }
}
void as(M A,M av,M B){color(A,B);while(av){M v=lo(av);av-=v;as(A|v,av&~n2[ix(v)],B);}}
void bs(M B,M av){as(0,full&~B,B);while(av){M v=lo(av);av-=v;bs(B|v,av&~n3[ix(v)]);}}
int main(){
 while(scanf("%d%d%d%d",&n,p,p+1,p+2)==4){
  full=(1u<<n)-1;ports=(1u<<p[0])|(1u<<p[1])|(1u<<p[2]);
  for(int i=0;i<n;i++)if(scanf("%u",nb+i)!=1)return 1;
  if(scanf("%d",&nc)!=1)return 1;for(int i=0;i<nc;i++)if(scanf("%u",cy+i)!=1)return 1;
  for(int i=0;i<n;i++){n2[i]=nb[i]|nxt(nb[i])|(1u<<i);n3[i]=n2[i]|nxt(n2[i]);}
  memset(tab,0,sizeof(tab));bs(0,full);fwrite(tab,1,sizeof(tab),stdout);
 }
}
"""
with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/"t.cpp").write_text(src)
    subprocess.run(["c++","-O3",str(path/"t.cpp"),"-o",str(path/"t")],check=True)
    raw=subprocess.run([str(path/"t")],input=("\n".join(lines)+"\n").encode(),
                       stdout=subprocess.PIPE,check=True).stdout
assert len(raw)==615*len(meta) and len(meta)==5638
X=np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,615),axis=1,count=4913,
                bitorder="little").reshape(-1,17,17,17)
print("pool ready",round(time.monotonic()-start,1),flush=True)

# Reserve a perfect matching. Impose q and R-q on its two port profiles.
# Then each remaining cycle is independent, but its two cycle ports are
# unrestricted. A closed transfer word yields compatible local triples.
def minimal(values):
    out=[]
    for t in sorted(set(values),key=lambda t:(t.bit_count(),t)):
        if not any((t&u)==u for u in out):out.append(t)
    return out
allbits=(1<<17)-1
perms=list(it.permutations(range(3)))
@lru_cache(None)
def generators(q):
    allowed=[j for j,p in enumerate(P) if all(x>=y for x,y in zip(p,q))]
    seen=set()
    for perm in perms:
        y=X.transpose((0,)+tuple(1+j for j in perm))
        L=np.take(y,allowed,axis=3).max(axis=3)
        # Input i promises the predecessor accepts i: an actual left
        # profile with a superset of i's seam-neighbours can replace i.
        t=(((D@L)>0).astype(np.uint8)@E)>0
        packed=np.packbits(t.reshape(len(t),289),axis=1,bitorder="little")
        seen.update(int.from_bytes(row.tobytes(),"little") for row in packed)
    mn=minimal(seen)
    print("matching contract",q,"distinct transfers",len(seen),"minimal",len(mn),
          "min entries",min(t.bit_count() for t in mn),flush=True)
    return tuple(mn)

def certificate(pair):
    fam=[generators(q) for q in pair]
    mats=[np.array([[(t>>(17*i))&allbits for i in range(17)] for t in f],np.uint32) for f in fam]
    @lru_cache(None)
    def images(letter,mask):
        if not mask:return (0,)
        idx=[i for i in range(17) if mask>>i&1]
        return tuple(minimal(np.bitwise_or.reduce(mats[letter][:,idx],axis=1).tolist()))
    @lru_cache(None)
    def reach(p,word):
        if not word:return (1<<p,)
        return tuple(minimal(t for s in reach(p,word[:-1]) for t in images(word[-1],s)))
    def diag(word):
        return [p for p in range(17) if all(s>>p&1 for s in reach(p,word))]
    @lru_cache(None)
    def rotation_anchor(word):
        for k in range(len(word)):
            w=word[k:]+word[:k]
            d=diag(w)
            if d:return k,d
        return None
    tests=[("K4",nx.complete_graph(4),[(0,1,2,3)]),
           ("prism",nx.circular_ladder_graph(3),[(0,1,2),(3,4,5)]),
           ("Petersen",nx.petersen_graph(),[(0,1,2,3,4),(5,7,9,6,8)])]
    proved=[]
    for name,g,cycles in tests:
        remove={tuple(sorted((a,b))) for cyc in cycles for a,b in zip(cyc,cyc[1:]+cyc[:1])}
        assert remove<=set(map(lambda e:tuple(sorted(e)),g.edges))
        matching=sorted(tuple(sorted(e)) for e in g.edges if tuple(sorted(e)) not in remove)
        assert sorted(it.chain.from_iterable(matching))==list(range(len(g)))
        first=None
        for bits in it.product(range(2),repeat=len(matching)):
            lab={u:i for (a,b),bit in zip(matching,bits) for u,i in [(a,bit),(b,1-bit)]}
            words=[tuple(lab[v] for v in cyc) for cyc in cycles]
            proofs=[rotation_anchor(w) for w in words]
            if all(p is not None for p in proofs):
                first=(bits,words,proofs);break
        print(name,"uniform product anchor with fixed matching:",first,flush=True)
        if first is not None:proved.append(name)
    print("single-source images cached",images.cache_info().currsize,"seconds",round(time.monotonic()-start,1),flush=True)
    return proved

for q in [(0,1,1,2),(0,1,0,2),(0,1,2,2),(0,1,1,3),(0,0,0,3),(0,0,2,0)]:
    bar=tuple(r-s for s,r in zip(q,R))
    if len(certificate((q,bar)))==3:break
    if time.monotonic()-start>195:break
```
