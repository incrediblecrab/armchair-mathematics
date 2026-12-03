```python
import itertools as it
import shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher

# K4 is two matched pairs joined by a K2,2. Check both choices of
# which pair is exposed first. If neither pair has a universal response
# guarantee, test those four actual lobes, not a stronger online game.
start=time.monotonic()
def g6(h): return nx.to_graph6_bytes(h,header=False).strip().decode()
def bases():
    exe=shutil.which("geng") or shutil.which("nauty-geng")
    if exe:
        return [s.decode() for n in range(4,15,2) for s in
                subprocess.check_output([exe,"-cq","-d3","-D3",str(n)]).splitlines()]
    out=[]; prev=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in range(4,15,2):
        x,y=n-2,n-1; buckets,cur,labels=defaultdict(list),[],set()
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
lines=[];meta=[]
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
unique={}
for p in it.permutations(range(3)):
    y=X.transpose((0,)+tuple(1+j for j in p))
    pack=np.packbits(y.reshape(len(y),-1),axis=1,bitorder="little")
    for j,k in enumerate(pack):unique.setdefault(k.tobytes(),(*meta[j],p))
N=len(unique);origin=list(unique.values())
X=np.unpackbits(np.frombuffer(b"".join(unique),np.uint8).reshape(-1,615),
                axis=1,count=4913,bitorder="little").reshape(-1,17,17,17)
R=(1,1,2,3)
P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
   for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
E=np.array([[all(a+b>=r for a,b,r in zip(x,y,R)) for y in P] for x in P],np.uint8)
pow2=1<<np.arange(17,dtype=np.uint32)
M=X@pow2
def project(a,axis):
    return np.stack([np.bitwise_or.reduce(np.take(a,np.flatnonzero(e),axis=axis),axis=axis)
                     for e in E],axis=axis)
H=project(project(M,1),2)
# H[l,a,b] gives all third-port profiles in type l which accept external
# profiles a,b at the first two ports. No restriction on the third port.
U=1<<17
seam=np.zeros(U,np.int32)
for j,row in enumerate(E):
    val=sum(1<<i for i,b in enumerate(row) if b)
    seam[1<<j:1<<(j+1)]=seam[:1<<j]|val
def imin(a):
    keep=[]
    for t in sorted(np.unique(a).tolist(),key=lambda z:(z.bit_count(),z)):
        if not any((t&u)==u for u in keep):keep.append(t)
    return keep
S=[imin(H[:,a,b]) for a,b in it.product(range(17),repeat=2)]
W=np.array([[all(int(seam[i])&j for i in f for j in h) for h in S] for f in S])
# Inputs on first vertex (a,b), second vertex (c,d), right internal edge.
# The two right vertices receive respectively (a,c) and (b,d).
W=W.reshape(17,17,17,17).transpose(0,2,1,3)
print("exact labelled types",N,"universally accepted K2,2 boundary tuples",int(W.sum()),
      "out of",17**4,flush=True)
def asbits(a):return int.from_bytes(np.packbits(a.ravel(),bitorder="little").tobytes(),"little")
def setbits(mask):
    while mask:
        z=mask&-mask;yield z.bit_length()-1;mask-=z
ALL=(1<<N)-1
# For each concrete triple at the first vertex, bitset of types at the
# second vertex able to realize a universally extendable first block.
hits=np.packbits((seam[M][:,:,:,None] & pow2)!=0,axis=0,bitorder="little")
box=[]
for a,b,i in it.product(range(17),repeat=3):
    cd=W[a,b]
    box.append(int.from_bytes(np.bitwise_or.reduce(hits[:,:,:,i][:,cd],axis=1,
                               initial=np.uint8(0)).tobytes(),"little"))
order=sorted(range(4913),key=lambda j:-box[j].bit_count())
goodidx=np.array([j for j in order if box[j]],int)
rows=X.reshape(N,4913)
miss=[]; hist=Counter()
for l in range(N):
    covered=0
    for j in goodidx[rows[l,goodidx].astype(bool)]:
        covered|=box[j]
        if covered==ALL:break
    mask=ALL^covered
    hist[mask.bit_count()]+=1
    miss.extend((l,r) for r in setbits(mask))
print("one-sided guarantee misses",len(miss),"ordered pairs;",sorted(hist.items()),
      "seconds",round(time.monotonic()-start,1),flush=True)
assert len(miss)<=204
def first_rows(l,r):
    return (seam[M[l]][:,:,None,None]&M[r][None,None,:,:])!=0
def response(l,r):
    return ((seam[H[l]][:,:,None,None]&H[r][None,None,:,:])!=0).transpose(0,2,1,3)
front=[asbits(first_rows(l,r)) for l,r in miss]
back=[asbits(response(l,r)) for l,r in miss]
neg=[];worst=17**4+1;widx=None
for i,f in enumerate(front):
    for j,b in enumerate(back):
        n=(f&b).bit_count()
        if n<worst:worst=n;widx=i,j
        if n==0:neg.append(miss[i]+miss[j])
print("K4 residual four-type tuples",len(miss)**2,"incompatible",len(neg),
      "least number of completing exposed tuples",worst if miss else None,flush=True)
if not neg:
    print("K4 EXHAUSTED:",N**4,"ordered exact table choices;",
          (6*len(meta))**4,"ordered lobe/port-bijection choices counting roots of the listed bases")
if widx:
    choice=miss[widx[0]]+miss[widx[1]]
    print("tight residual example",[(origin[i]) for i in choice])
if neg:
    # Produce a complete intact object for the certificate phase.
    choice=neg[0];G=nx.Graph();pmap={}
    for u,(typ,neigh) in enumerate(zip(choice,[(2,3,1),(2,3,0),(0,1,3),(0,1,2)])):
        code,v,p=origin[typ];h=nx.from_graph6_bytes(code.encode());ports=sorted(h[v]);h.remove_node(v)
        G.add_edges_from(((u,x),(u,y)) for x,y in h.edges)
        for t,k in zip(neigh,p):pmap[u,t]=(u,ports[k])
    for u,v in it.combinations(range(4),2):G.add_edge(pmap[u,v],pmap[v,u])
    G=nx.convert_node_labels_to_integers(G,ordering="sorted")
    print("UNRESTRICTED CANDIDATE graph6",g6(G),"types",[origin[i] for i in choice],flush=True)

# Also save a *short* portable basis of family members that cause the
# one-sided exceptions, for testing symmetry and certificates independently.
print("types in exceptional pairs",len({i for pair in miss for i in pair}))
if len({i for pair in miss for i in pair})<=80:
    print("exceptional type representatives",[origin[i] for i in sorted({i for pair in miss for i in pair})])
```
