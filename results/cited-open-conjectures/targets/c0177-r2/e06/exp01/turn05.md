```python
import shutil, subprocess, tempfile
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import numpy as np
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver

# Independently usable seam contracts: choose four lower distance bounds
# q at one end of an edge and R-q at its other end. Unlike an exact
# profile, q can allow more than one port colour.
R=(1,1,2,3)
Q=list(product(*(range(r+1) for r in R)))
P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
   for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
perms=list(permutations(range(3)))
def g6(h):
    return nx.to_graph6_bytes(h,header=False).strip().decode()

def small():
    geng=shutil.which("geng") or shutil.which("nauty-geng")
    if geng:
        return [s.decode() for n in range(4,15,2) for s in
                subprocess.check_output([geng,"-cq","-d3","-D3",str(n)]).splitlines()]
    prev=[((0,1),)*3,((0,0),(0,1),(1,1))]
    out=[]
    for n in range(4,15,2):
        x,y=n-2,n-1
        buckets,cur,labels=defaultdict(list),[],set()
        def add(edges):
            edges=tuple(sorted((min(a,b),max(a,b)) for a,b in edges))
            if edges in labels:return
            labels.add(edges)
            cnt=Counter(edges)
            h=nx.Graph();h.add_nodes_from(range(n))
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
            buckets[key].append(h);cur.append(edges)
            if len(cnt)==len(edges) and all(a!=b for a,b in edges):out.append(g6(h))
        for E in prev:
            if n<14:
                for a,b in set(E):
                    rest=list(E);rest.remove((a,b))
                    add(rest+[(a,x),(x,b),(x,y),(y,y)])
                    add(rest+[(a,x),(x,y),(x,y),(y,b)])
            if any(a==b for a,b in E) or len(E)-len(set(E))>2:continue
            seen=set()
            for i,j in combinations(range(len(E)),2):
                k=E[i],E[j]
                if k in seen:continue
                seen.add(k)
                rest=[e for q,e in enumerate(E) if q not in (i,j)]
                if len(set(rest))!=len(rest):continue
                (a,b),(c,d)=k
                add(rest+[(a,x),(b,x),(c,y),(d,y),(x,y)])
        prev=cur
    return out

def canon(c):
    i=c.index(min(c));c=c[i:]+c[:i]
    return min(c,c[:1]+c[:0:-1])
cycles=[sorted(set(canon(c) for c in permutations(set(range(6))-{v}))) for v in range(6)]
pw=[12**i for i in range(6)]
act=np.zeros((720,6,12),dtype=np.int32)
for j,f in enumerate(permutations(range(6))):
    for v in range(6):
        act[j,v]=[pw[f[v]]*cycles[f[v]].index(canon(tuple(f[w] for w in c))) for c in cycles[v]]
opts=[tuple(-1 if i==d else ((i-d-1)%5%2)^bit for i in range(5))
      for d in range(5) for bit in (0,1)]
allow={(a,b):[sum(1<<j for j,t in enumerate(opts) if s[a]<0 or t[b]<0 or s[a]!=t[b])
              for s in opts] for a,b in product(range(5),repeat=2)}
def six(rows):
    masks={(v,u):allow[rows[v].index(u),rows[u].index(v)] for v,u in combinations(range(6),2)}
    def rec(v,ds):
        if v==6:return True
        d=ds[v]
        while d:
            bit=d&-d;d-=bit;i=bit.bit_length()-1
            rest=ds[:]
            for u in range(v+1,6):
                rest[u]&=masks[v,u][i]
                if not rest[u]:break
            else:
                if rec(v+1,rest):return True
        return False
    return rec(0,[1023]*6)
codes=small()
assert Counter(ord(s[0])-63 for s in codes)=={4:1,6:2,8:5,10:19,12:85,14:509}
rim=nx.cycle_graph(16)
rim.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
codes.append(g6(rim))
seen=np.zeros(12**6,dtype=bool)
for k in range(len(seen)):
    if seen[k]:continue
    ids=[k//m%12 for m in pw]
    seen[sum(act[:,v,t] for v,t in enumerate(ids))]=True
    rows=[cycles[v][t] for v,t in enumerate(ids)]
    if not six(rows):
        print("sharp rows"," ".join("".join(map(str,row)) for row in rows))
        h=nx.Graph();h.add_nodes_from(range(30))
        for v,row in enumerate(rows):
            for i,w in enumerate(row):
                h.add_edge(5*v+i,5*v+(i+1)%5)
                h.add_edge(5*v+i,5*w+rows[w].index(v))
        codes.append(g6(h))
assert len(codes)==629
meta=[];lines=[]
for code in codes:
    h=nx.from_graph6_bytes(code.encode());cuts=set(nx.articulation_points(h))
    for v in h:
        ps=sorted(h[v])
        if v in cuts or any(h.has_edge(a,b) for a,b in combinations(ps,2)):continue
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
    M x=lo(un),cc=0; bool odd=false;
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
  for(int i=0;i<n;i++)scanf("%u",nb+i);
  scanf("%d",&nc);for(int i=0;i<nc;i++)scanf("%u",cy+i);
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
assert len(raw)==615*len(meta)
X=np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,615),axis=1,count=4913,
                bitorder="little").reshape(-1,17,17,17)
assert len(X)==5638
dom=[[i for i,s in enumerate(P) if all(a>=b for a,b in zip(s,q))] for q in Q]
word=np.array([sum(1<<i for i,g in enumerate(dom) if p in g) for p in range(17)],np.uint64)
def translate(a,axis):
    shape=list(a.shape);shape.pop(axis)
    zero=np.zeros(shape,dtype=np.uint64)
    return np.stack([np.bitwise_or.reduce(np.take(a,g,axis=axis),axis=axis) if g else zero
                     for g in dom],axis=axis)
# C[i,j] is a 48-bit word with the jointly attainable third-port contracts.
def convert(batch):
    a=np.bitwise_or.reduce(np.where(batch,word,np.uint64(0)),axis=3)
    return translate(translate(a,1),2)
sh=(48,48,48)
def cube(c):
    return (c[:,:,None]>>np.arange(48,dtype=np.uint64)&np.uint64(1)).astype(bool)
def symmeet(t):
    return np.logical_and.reduce([t.transpose(o) for o in perms])
families={"all":list(range(len(X)))}
# Check whether conditioning only on a few small difficult lobe types is needed.
for n in (6,8,10,12,14,16,30):
    families[str(n)]=[i for i,(code,v) in enumerate(meta) if ord(code[0])-63==n]
peter=nx.petersen_graph()
pcodes={s for s in codes if ord(s[0])-63==10 and nx.is_isomorphic(nx.from_graph6_bytes(s.encode()),peter)}
families["Pminus"]=[i for i,(s,v) in enumerate(meta) if s in pcodes]
families["nonP"]=[i for i,(s,v) in enumerate(meta) if s not in pcodes]
univ={}
for name,ind in families.items():
    c=np.full((48,48),(1<<48)-1,dtype=np.uint64)
    for k in range(0,len(ind),96):
        c &= np.bitwise_and.reduce(convert(X[ind[k:k+96]]),axis=0)
    univ[name]=symmeet(cube(c))
    print("contract triples admitted by EVERY lobe and port order:",name,int(univ[name].sum()),flush=True)

# Inclusion-minimal forbidden contract triples generate all forbidden
# triples. With threshold literals, one forbidden triple is one clause.
def nogoods(t):
    dims=(2,2,3,4)*3
    bad=(~t).reshape(dims)
    minimal=bad.copy()
    for ax in range(12):
        pred=np.roll(bad,1,axis=ax)
        sl=[slice(None)]*12;sl[ax]=0;pred[tuple(sl)]=False
        minimal&=~pred
    out=[]
    for row in np.argwhere(minimal):
        out.append([(j//4,j%4,int(v)) for j,v in enumerate(row) if v])
    return out
ng={name:nogoods(t) for name,t in univ.items()}
def skeleton_sat(sk,names,show=False):
    edges=sorted(tuple(sorted(e)) for e in sk.edges)
    nbr={u:sorted(sk[u]) for u in sk}
    label={e:i for i,e in enumerate(edges)}
    def lit(u,j,c,k):
        v=nbr[u][j]; e=(min(u,v),max(u,v)); i=label[e]
        return (1+7*i+sum(R[:c])+k-1 if u<v else
                -(1+7*i+sum(R[:c])+R[c]-k))
    with Solver(name="g4") as sol:
        for i,e in enumerate(edges):
            for c,r in enumerate(R):
                off=7*i+sum(R[:c])
                for k in range(1,r):
                    sol.add_clause([-(off+k+1),off+k])
        for u in sk:
            for a in ng[names[u]]:
                sol.add_clause([-lit(u,j,c,k) for j,c,k in a])
        if not sol.solve():return False
        m=set(sol.get_model())
    assignments={}
    for u in sk:
        rows=[tuple(sum(lit(u,j,c,k) in m for k in range(1,r+1)) for c,r in enumerate(R))
              for j in range(3)]
        assert univ[names[u]][tuple(Q.index(q) for q in rows)]
        assignments[u]=rows
    for u,v in edges:
        assert tuple(a+b for a,b in zip(assignments[u][nbr[u].index(v)],assignments[v][nbr[v].index(u)]))==R
    if show:
        print("contracts at lower-numbered ends of lexicographically sorted edges:",
              ["".join(map(str,assignments[u][nbr[u].index(v)])) for u,v in edges])
    return True
for name,sk in [("K4",nx.complete_graph(4)),("prism",nx.circular_ladder_graph(3)),("Petersen",peter)]:
    got=[]
    for f in families:
        if skeleton_sat(sk,[f]*len(sk),show=(f=="all")):got.append(f)
    print("uniform robust families on",name,got,flush=True)
    if "all" not in got and "nonP" in got and "Pminus" in got:
        autos=list(GraphMatcher(sk,sk).isomorphisms_iter())
        done=set(); yes=no=0; first=None
        for b in range(1<<len(sk)):
            if b in done:continue
            orb={sum(1<<f[u] for u in sk if b>>u&1) for f in autos}
            done.update(orb)
            names=["Pminus" if b>>u&1 else "nonP" for u in sk]
            if skeleton_sat(sk,names):yes+=len(orb)
            else:
                no+=len(orb)
                if first is None:first=b
        print("P/nonP robust certificates by marked subset:",name,yes,"success",no,"unresolved; first",first)
```
