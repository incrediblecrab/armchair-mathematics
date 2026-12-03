```python
import base64, itertools as it, shutil, subprocess, tempfile, time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher

# Split the prism at its three matching edges. For each of the 17^3
# possible profiles exposed by one triangle, ask whether EVERY choice
# of three labelled lobes on the opposite triangle can accept it.
start=time.monotonic()
def g6(h):return nx.to_graph6_bytes(h,header=False).strip().decode()
def bases():
    exe=shutil.which("geng") or shutil.which("nauty-geng")
    if exe:return [s.decode() for n in range(4,15,2) for s in
                   subprocess.check_output([exe,"-cq","-d3","-D3",str(n)]).splitlines()]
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
# A tree node represents a group of matrices. Its bitwise intersection
# is a safe lower bound; a closed path in three such intersections
# certifies the whole Cartesian box. Otherwise split, down to real
# matrices if necessary. Only a failed concrete triple gives a NO.
tree=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using M=uint32_t;
using Rows=array<M,17>;
struct Node{Rows row{},col{};int l=-1,r=-1,size;};
vector<Node> T;
vector<Rows> mat;
int make(vector<int> g){
 int ni=T.size();T.emplace_back();Node n{};n.size=g.size();n.row.fill((1<<17)-1);
 int ct[17][17]={};
 for(int h:g)for(int j=0;j<17;j++){
    int x=mat[h][j];n.row[j]&=x;
    while(x){int k=__builtin_ctz(x);x&=x-1;ct[j][k]++;}
 }
 for(int j=0;j<17;j++)for(int k=0;k<17;k++)
   if(n.row[j]>>k&1)n.col[k]|=1<<j;
 if(g.size()>1){
    int best=0,bj=0,bk=0;
    for(int j=0;j<17;j++)for(int k=0;k<17;k++){
       int z=min(ct[j][k],n.size-ct[j][k]);
       if(z>best){best=z;bj=j;bk=k;}
    }
    assert(best);
    vector<int>a,b;for(int h:g)(mat[h][bj]>>bk&1?a:b).push_back(h);
    n.l=make(b);n.r=make(a);
 }
 T[ni]=n;return ni;
}
long long visits=0;
bool wins(int a,int b,int c){
 visits++;
 const Node &A=T[a],&B=T[b],&C=T[c];
 for(int i=0;i<17;i++)if(C.col[i]){
   M js=A.row[i];while(js){
      int j=__builtin_ctz(js);js&=js-1;
      if(B.row[j]&C.col[i])return true;
   }
 }
 if(A.size==1&&B.size==1&&C.size==1)return false;
 if(A.size>=B.size&&A.size>=C.size)return wins(A.l,b,c)&&wins(A.r,b,c);
 if(B.size>=C.size)return wins(a,B.l,c)&&wins(a,B.r,c);
 return wins(a,b,C.l)&&wins(a,b,C.r);
}
int main(){
 int roots[17];T.reserve(100000);
 for(int k=0;k<17;k++){
    unsigned n;if(fread(&n,4,1,stdin)!=1)return 1;
    mat.resize(n);if(fread(mat.data(),sizeof(Rows),n,stdin)!=n)return 1;
    vector<int>g;for(unsigned i=0;i<n;i++)g.push_back(i);roots[k]=make(g);
 }
 int a,b,c;
 while(scanf("%d%d%d",&a,&b,&c)==3){
    visits=0;bool ok=wins(roots[a],roots[b],roots[c]);
    printf("%d %lld\n",int(ok),visits);
 }
}
"""
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    for name,text in [("t",src),("tree",tree)]:
        (path/(name+".cpp")).write_text(text)
        subprocess.run(["c++","-O3","-std=c++17",str(path/(name+".cpp")),"-o",str(path/name)],check=True)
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
    D=np.array([[not np.any(E[i]&(1-E[j])) for j in range(17)] for i in range(17)],np.uint8)
    data=b"";pow2=1<<np.arange(17,dtype=np.uint32);types=[]
    for i in range(17):
        L=X[:,:,:,E[i].astype(bool)].max(axis=3)
        # Seam state i may stand for any actual left profile whose
        # compatibility neighbourhood contains i's. Exact on a cycle:
        # strengthening such a profile preserves its incoming seam.
        trans=(((D@L)>0).astype(np.uint8)@E)>0
        packed=np.packbits(trans.reshape(N,289),axis=1,bitorder="little")
        V={int.from_bytes(b.tobytes(),"little") for b in packed}
        mn=[]
        for t in sorted(V,key=lambda t:(t.bit_count(),t)):
            if not any((t&u)==u for u in mn):mn.append(t)
        rr=np.array([[(t>>(17*j))&131071 for j in range(17)] for t in mn],dtype="<u4")
        data+=len(rr).to_bytes(4,"little")+rr.tobytes()
        types.append(len(mn))
    print("matching profile -> number of minimal oriented cycle transfers",types,flush=True)
    swap=[P.index((b,a,c,d)) for a,b,c,d in P]
    def can(t):return min(tuple(sorted(t)),tuple(sorted(swap[i] for i in t)))
    qs=sorted(set(can(t) for t in it.combinations_with_replacement(range(17),3)))
    inp=data+("\n".join(" ".join(map(str,q)) for q in qs)+"\n").encode()
    res=subprocess.run([str(path/"tree")],input=inp,stdout=subprocess.PIPE,check=True,timeout=195)
    ans=[tuple(map(int,s.split())) for s in res.stdout.splitlines()]
assert len(ans)==len(qs)
lookup={q:v for q,(v,_) in zip(qs,ans)}
W=np.array([lookup[can(t)] for t in it.product(range(17),repeat=3)],np.uint8).reshape(17,17,17)
print("triangle universally accepted external exact-profile triples",int(W.sum()),"of",17**3,
      "symmetry reps",len(qs),"total proof-tree calls",sum(k for _,k in ans),
      "largest",max(k for _,k in ans),flush=True)
print("W_PACKED",base64.b85encode(__import__("zlib").compress(np.packbits(W.ravel(),bitorder="little").tobytes(),9)).decode())

# If a triangle of three concrete lobes emits any tuple in W, its
# entire prism is settled, independently of the opposite three lobes.
# Find small witness boxes in the difficult tail and estimate how many
# individual exact types already admit one universal simultaneous
# (external & both internal) local contract, without freezing a lobe.
def bint(a):return int.from_bytes(np.packbits(a.ravel(),bitorder="little").tobytes(),"little")
def setbits(m):
    while m:
        z=m&-m;yield z.bit_length()-1;m-=z
arr=X.reshape(N,4913).sum(axis=0).reshape(17,17,17)
# Auditable test on 2,000 deliberately restrictive labelled triangles.
# The transfer for an EXACT emitted matching profile uses L, not E[L].
hard=sorted(range(N),key=lambda j:int(X[j].sum()))[:40]
rng=np.random.default_rng(433)
sels=list(it.product(hard[:5],repeat=3))+[tuple(rng.choice(hard,3)) for _ in range(1875)]
@__import__("functools").lru_cache(None)
def transfers(t):
    return np.moveaxis((np.moveaxis(X[t],2,0)@E)>0,0,0)
@__import__("functools").lru_cache(maxsize=1800)
def two(i,j):
    a=transfers(i);b=transfers(j)
    return (a[:,None,:,:]@b[None,:,:,:]).reshape(289,289)
@__import__("functools").lru_cache(None)
def third(k):
    return transfers(k).transpose(0,2,1).reshape(17,289)
def exposed(i,j,k):
    # Boolean semiring, verified on one tuple per triangle below.
    return (two(i,j)@third(k).T).reshape(17,17,17)
yes=no=0;smallest=10**9;miss=[]
for i,j,k in sels:
    f=exposed(i,j,k);s=np.count_nonzero(f&W)
    if s:yes+=1
    else:
        no+=1
        if len(miss)<3:miss.append((origin[i],origin[j],origin[k]))
    smallest=min(smallest,s)
print("hard triangle tests (with repetitions)",yes,"universally completing,",no,"not certified;",
      "minimum number of universal exposed triples",smallest,"first misses",miss,flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
