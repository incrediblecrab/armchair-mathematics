```python
import itertools as it
import shutil, subprocess, tempfile, time
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver

start=time.monotonic()
R=(1,1,2,3)
Q=list(it.product(*(range(r+1) for r in R)))
P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
   for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
E=np.array([[all(a+b>=r for a,b,r in zip(x,y,R)) for y in P] for x in P],bool)
def g6(h):return nx.to_graph6_bytes(h,header=False).strip().decode()
def bases():
    geng=shutil.which("geng") or shutil.which("nauty-geng")
    if geng:return [s.decode() for n in range(4,15,2) for s in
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
perms=list(it.permutations(range(3)))
weights=1<<np.arange(17,dtype=np.uint32)
# One row per distinct labelled lobe table. Entry ij is its set of
# remaining-port profiles after the other two contracts have been imposed.
unique={}
for p in perms:
    y=X.transpose((0,)+tuple(1+j for j in p))
    pack=np.packbits(y.reshape(len(y),-1),axis=1,bitorder="little")
    for j,k in enumerate(pack):unique.setdefault(k.tobytes(),(meta[j],p))
del X,raw
N=len(unique)
X=np.unpackbits(np.frombuffer(b"".join(unique),np.uint8).reshape(-1,615),
                axis=1,count=4913,bitorder="little").reshape(-1,17,17,17)
M0=X@weights
del X
dom=[[i for i,p in enumerate(P) if all(a>=b for a,b in zip(p,q))] for q in Q]
def trans(a,axis):
    sh=list(a.shape);sh.pop(axis)
    return np.stack([np.bitwise_or.reduce(np.take(a,g,axis=axis),axis=axis) if g else np.zeros(sh,np.uint32)
                     for g in dom],axis=axis)
# Store type as fastest dimension. The resulting 163 MB is reused for all tests.
M=np.empty((48,48,N),np.uint32)
for j in range(0,N,256):
    M[:,:,j:j+256]=trans(trans(M0[j:j+256],1),2).transpose(1,2,0)
print("distinct labelled exact tables",N,"root choices",len(meta),"seconds",round(time.monotonic()-start,1),flush=True)

def minimal(arr):
    if not arr.min():return (0,)
    r=[]
    for a in sorted(np.unique(arr).tolist(),key=lambda x:(x.bit_count(),x)):
        if not any((a&b)==b for b in r):r.append(a)
    return tuple(r)
families={};fam=[]
def register(ms):
    if ms not in families:families[ms]=len(fam);fam.append(ms)
    return families[ms]
ids=np.zeros((48,48),np.int32)
for i in range(48):
    for j in range(i,48):
        ids[i,j]=ids[j,i]=register(minimal(M[i,j]))
U=1<<17
neighbour=np.zeros(U,np.int32)
for j,row in enumerate(E):
    val=sum(1<<i for i,b in enumerate(row) if b)
    neighbour[1<<j:1<<(j+1)]=neighbour[:1<<j]|val
# A four-contract pattern is a universal block witness if *every*
# labelled pair has some internal seam compatible with those contracts.
def relation():
    seen=sorted(set(it.chain.from_iterable(fam)))
    queries=(U-1)^neighbour[seen]; ix={s:i for i,s in enumerate(seen)}
    check=np.zeros((len(fam),len(fam)),bool)
    by=[np.array([ix[s] for s in f],int) for f in fam]
    for j,ms in enumerate(fam):
        contains=np.zeros(U,bool);contains[list(ms)]=True
        for bit in range(17):
            t=contains.reshape(-1,2,1<<bit);t[:,1]|=t[:,0]
        bad=contains[queries]
        check[:,j]=[not bad[a].any() for a in by]
    assert np.array_equal(check,check.T)
    return check
check=relation()
B=check[ids[:,:,None,None],ids[None,None,:,:]]
print("families of minimal available matching-port masks",len(fam),
      "largest antichain",max(map(len,fam)),"universal four-contract rows",int(B.sum()),"of",48**4,flush=True)

graphs=[("K4",nx.complete_graph(4)),("prism",nx.circular_ladder_graph(3)),("Petersen",nx.petersen_graph())]
def wire(g):
    matching=sorted(tuple(sorted(e)) for e in nx.max_weight_matching(g,maxcardinality=True))
    assert len(matching)*2==len(g)
    ext=sorted(set(tuple(sorted(e)) for e in g.edges)-set(matching))
    half=lambda u:[(u,v) for v in sorted(g[u]) if (min(u,v),max(u,v)) in ext]
    blocks=[half(u)+half(v) for u,v in matching]
    def threshold(u,v,c,k):
        off=7*ext.index((min(u,v),max(u,v)))+sum(R[:c])
        return off+k if u<v else -(off+R[c]+1-k)
    coords=[[threshold(u,v,c,k) for u,v in block for c,r in enumerate(R) for k in range(1,r+1)]
            for block in blocks]
    base=[]
    for j in range(len(ext)):
        for c,r in enumerate(R):
            off=7*j+sum(R[:c]);base.extend([-(off+k+1),off+k] for k in range(1,r))
    return matching,ext,blocks,coords,base

def forbidden(t):
    bad=(~t).reshape((2,2,3,4)*4)
    f=bad.copy()
    for ax in range(16):
        sl=[slice(None)]*16;sl[ax]=slice(1,None)
        pr=sl[:];pr[ax]=slice(None,-1)
        f[tuple(sl)]&=~bad[tuple(pr)]
    return [tuple(7*(j//4)+sum(R[:j%4])+int(k)-1 for j,k in enumerate(row) if k)
            for row in np.argwhere(f)]
ng=forbidden(B)
print("minimal forbidden universal block rows",len(ng),flush=True)
def getrows(m,coords):
    return [tuple(Q.index(tuple(sum(a[7*j+sum(R[:c])+k] in m for k in range(r))
                                for c,r in enumerate(R))) for j in range(4)) for a in coords]
bar=[Q.index(tuple(r-q for r,q in zip(R,x))) for x in Q]
def verify(rows,blocks):
    half={uv:q for b,s in zip(blocks,rows) for uv,q in zip(b,s)}
    assert all(half[v,u]==bar[q] for (u,v),q in half.items())
for name,g in graphs:
    matching,ext,blocks,coords,base=wire(g)
    with Solver(name="g4",bootstrap_with=base) as s:
        for a in coords:s.append_formula([[-a[j] for j in cl] for cl in ng])
        if s.solve():
            rows=getrows(set(s.get_model()),coords);verify(rows,blocks)
            assert all(B[t] for t in rows)
            print(name,"ALL MIXTURES certified by same four-contract rows",matching,rows,flush=True)
        else:print(name,"no single universal block-contract assignment",flush=True)

# Give ONE block advance knowledge of both its actual lobes. Other blocks
# still use the universal relation. Enumerate feasible exact boundary
# profiles of that distinguished block via maximal complementary demands.
# For every winning contract row, all actual type pairs supporting it are
# covered at once (one seam-state rectangle per internal profile).
def first_block(name,g,limit):
    deadline=time.monotonic()+limit
    matching,ext,blocks,coord,base=wire(g)
    with Solver(name="g4",bootstrap_with=base) as s:
        for a in coord[1:]:s.append_formula([[-a[j] for j in cl] for cl in ng])
        # Only the union of four-port patterns matters, not its completions.
        # Minimize own demands greedily; all harder own demands are no
        # better for the distinguished block.
        first=coord[0]
        mins=[]
        while s.solve():
            if time.monotonic()>deadline:
                print(name,"partial list",len(mins),"minimal first-block demands",flush=True);break
            m=set(s.get_model())
            forced=[-l for l in first if l not in m]
            for l in first:
                if l in m and s.solve(assumptions=forced+[-l]):
                    m=set(s.get_model());forced=[-v for v in first if v not in m]
            row=getrows(m,coord)
            verify(row,blocks);assert all(B[t] for t in row[1:])
            mins.append(row[0]);s.add_clause([-l for l in first if l in m])
    print(name,"first-block demand rows",len(mins),flush=True)
    if not mins:return
    # Bit vectors of possible choices at the second end. Use only a
    # first lobe's exact matching profile; its opposite may be any
    # neighbour of that profile in the intact-distance seam relation.
    def bitset(x):return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
    @lru_cache(None)
    def rights(c,d,p):
        return bitset((M[c,d]&int(neighbour[1<<p]))!=0)
    @lru_cache(maxsize=180000)
    def cover(c,d,mask):
        out=0
        while mask:
            z=mask&-mask;mask-=z;out|=rights(c,d,z.bit_length()-1)
        return out
    # Demand rows supporting many pairs first; all exclusions remain exact.
    mins.sort(key=lambda t:-np.count_nonzero(M[t[:2]])*int(np.count_nonzero(M[t[2:]])))
    allr=(1<<N)-1;uncovered=0;checked=0;firstmiss=None;worst=0
    for i in range(N):
        if i%64==0 and time.monotonic()>deadline+15:
            print(name,"coverage budget after",i,"of",N,"left lobe types",flush=True);break
        covered=0
        for z,(a,b,c,d) in enumerate(mins,1):
            covered|=cover(c,d,int(M[a,b,i]))
            if covered==allr:break
        rem=allr^covered
        if rem and firstmiss is None:firstmiss=(i,(rem&-rem).bit_length()-1)
        uncovered+=rem.bit_count();checked+=1;worst=max(worst,z)
    print(name,"known-first-block pairs covered",checked*N-uncovered,"/",checked*N,
          "left types",checked,"worst rows scanned",worst,"first uncovered",firstmiss,flush=True)
    if not uncovered and checked==N:
        print(name,"ALL MIXTURES CERTIFIED by distinguishing pair",matching[0],flush=True)

for name,g in graphs:first_block(name,g,28)
print("seconds",round(time.monotonic()-start,1))
```
