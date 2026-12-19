```python
import itertools as it
import shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher

start=time.monotonic()
R=(1,1,2,3)
P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
   for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
E=np.array([[all(a+b>=r for a,b,r in zip(x,y,R)) for y in P] for x in P])
perms=list(it.permutations(range(3)))
def g6(h): return nx.to_graph6_bytes(h,header=False).strip().decode()

def small():
    geng=shutil.which("geng") or shutil.which("nauty-geng")
    if geng:
        return [s.decode() for n in range(4,15,2) for s in
                subprocess.check_output([geng,"-cq","-d3","-D3",str(n)]).splitlines()]
    out=[]; prev=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in range(4,15,2):
        x,y=n-2,n-1; buckets,cur,labels=defaultdict(list),[],set()
        def add(edges):
            edges=tuple(sorted((min(a,b),max(a,b)) for a,b in edges))
            if edges in labels:return
            labels.add(edges)
            cnt=Counter(edges);h=nx.Graph();h.add_nodes_from(range(n))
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
                seen.add(k)
                rest=[e for q,e in enumerate(es) if q not in (i,j)]
                if len(set(rest))!=len(rest):continue
                (a,b),(c,d)=k
                add(rest+[(a,x),(b,x),(c,y),(d,y),(x,y)])
        prev=cur
    return out

codes=small()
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

# Stronger than a fixed mixture: an adversary picks a lobe and port order
# at v AFTER seeing the actual port profiles already exposed. Can we always
# choose a row at v that both fits the incoming edges and wins the suffix?
# For d incoming edges, store for each incoming profile tuple the distinct
# sets of outgoing tuples that one labelled lobe can supply.
sets=[[set() for _ in range(17**d)] for d in range(3)]
last=np.ones((17,17,17),dtype=bool)
powers=np.array([1<<j for j in range(17)],np.uint32)
def project(a,axis):
    return np.stack([np.bitwise_or.reduce(np.take(a,np.flatnonzero(e),axis=axis),axis=axis)
                     for e in E],axis=axis)
for st in range(0,len(X),96):
    x=X[st:st+96]
    for perm in perms:
        y=x.transpose((0,)+tuple(1+j for j in perm))
        packed=np.packbits(y.reshape(len(y),-1),axis=1,bitorder="little")
        sets[0][0].update(map(bytes,packed))
        y=project(y,1)
        packed=np.packbits(y.reshape(len(y),17,289),axis=2,bitorder="little")
        for i in range(17):sets[1][i].update(map(bytes,packed[:,i]))
        y=project(y,2)
        words=(y@powers).reshape(len(y),289)
        for i in range(289):sets[2][i].update(words[:,i].tolist())
        last &= project(y,3).all(axis=0)
def minimize(a):
    keep=[]
    for t in sorted(a,key=lambda t:(t.bit_count(),t)):
        if not any((t&u)==u for u in keep):keep.append(t)
    return keep
for d in range(3):
    for i,ss in enumerate(sets[d]):
        a={int.from_bytes(b,"little") for b in ss} if d<2 else ss
        sets[d][i]=minimize(a) if d else sorted(a,key=int.bit_count)
    print("incoming arity",d,"outgoing set counts range",min(map(len,sets[d])),max(map(len,sets[d])))
print("incoming arity 3: universally extendable exact-neighbour triples",last.sum(),
      "of 4913; setup seconds",round(time.monotonic()-start,1),flush=True)

def order(sk):
    N=len(sk);edges=list(sk.edges)
    cut=[sum(((m>>u)^(m>>v))&1 for u,v in edges) for m in range(1<<N)]
    dp={0:(0,0,())}
    for m in range(1,1<<N):
        dp[m]=min((max(dp[m^(1<<v)][0],cut[m]),dp[m^(1<<v)][1]+17**cut[m],
                   dp[m^(1<<v)][2]+(v,)) for v in sk if m>>v&1)
    return dp[(1<<N)-1][::2]
def game(sk):
    width,seq=order(sk)
    print("exposure order",seq,"width",width,flush=True)
    if width>6:
        print("width exceeds dense-array limit");return
    cuts=[]
    edges=sorted(tuple(sorted(e)) for e in sk.edges)
    for k in range(len(seq)+1):
        pre=set(seq[:k])
        cuts.append([e for e in edges if (e[0] in pre)!=(e[1] in pre)])
    win=np.array(True)
    for k in reversed(range(len(seq))):
        before,after=cuts[k:k+2]
        same=[e for e in before if e in after]
        inc=[e for e in before if e not in same]
        out=[e for e in after if e not in same]
        d=len(inc); assert d+len(out)==3
        win=win.transpose([after.index(e) for e in same+out]).reshape(17**len(same),17**len(out))
        packed=np.ascontiguousarray(np.packbits(win,axis=1,bitorder="little"))
        tbytes=packed.shape[1]
        keys,idx=np.unique(packed.view("V%d"%tbytes).ravel(),return_inverse=True)
        idx=idx.reshape(-1)
        rows=np.zeros((len(keys),17**d),dtype=bool)
        for j,key in enumerate(keys):
            mask=int.from_bytes(key.tobytes(),"little")
            if not mask:continue
            if d==3:rows[j]=last.ravel()
            else:
                rows[j]=[all(t&mask for t in family) for family in sets[d]]
        win=rows[idx].reshape((17,)*len(before)).transpose([(same+inc).index(e) for e in before])
        print(" suffix from",seq[k],"winning frontier assignments",int(win.sum()),"/",win.size,
              "distinct continuation masks",len(keys),flush=True)
        if not win.any():return False
    return bool(win)
for name,sk in [("K4",nx.complete_graph(4)),("prism",nx.circular_ladder_graph(3)),("Petersen",nx.petersen_graph())]:
    print(name,"adaptive universal victory =",game(sk),flush=True)
print("seconds",round(time.monotonic()-start,1))
```
