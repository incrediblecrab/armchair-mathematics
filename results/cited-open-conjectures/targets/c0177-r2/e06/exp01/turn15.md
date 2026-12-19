```python
import base64, itertools as it, shutil, subprocess, tempfile, time, zlib
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import numpy as np
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

def pool():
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
    assert len(meta)==5638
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
    assert len(raw)==615*len(meta)
    X=np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,615),axis=1,count=4913,
                    bitorder="little").reshape(-1,17,17,17)
    unique={}
    for p in it.permutations(range(3)):
        y=X.transpose((0,)+tuple(1+j for j in p))
        pack=np.packbits(y.reshape(len(y),-1),axis=1,bitorder="little")
        for j,k in enumerate(pack):unique.setdefault(k.tobytes(),(*meta[j],p))
    keys=sorted(unique,key=lambda k:(int.from_bytes(k,"little").bit_count(),k))
    X=np.unpackbits(np.frombuffer(b"".join(keys),np.uint8).reshape(-1,615),
                    axis=1,count=4913,bitorder="little").reshape(-1,17,17,17)
    R=(1,1,2,3)
    P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
       for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
    E=np.array([[all(a+b>=r for a,b,r in zip(x,y,R)) for y in P] for x in P],np.uint8)
    D=np.array([[not np.any(E[i]&(1-E[j])) for j in range(17)] for i in range(17)],np.uint8)
    return X,[unique[k] for k in keys],P,E,D

# END OF REUSABLE POOL
me=Path(__file__).read_text().split("# END OF REUSABLE POOL")[0].encode()
print("POOL_SOURCE",base64.b85encode(zlib.compress(me,9)).decode(),flush=True)
start=time.monotonic()
X,origin,P,E,D=pool()
N=len(X);assert N==17624
powers=1<<np.arange(17,dtype=np.uint32)
def minimal(xs):
    if 0 in xs:return (0,)
    out=[]
    for m in sorted(set(xs),key=lambda m:(m.bit_count(),m)):
        if not any((m&k)==k for k in out):out.append(m)
    return tuple(out)
M=[]
for p in range(17):
    y=X[:,:,:,E[p].astype(bool)].max(axis=3)
    t=((D@y>0).astype(np.uint8)@E)>0
    M.append(t@powers)

# For given exterior words, propagate not just an anchored vertex but
# any initial set of cycle states. An antichain records ALL minimal
# reachable sets over all already exposed lobe choices. This time test
# ALL length-five words; an anchor may be at any of their five cuts.
@lru_cache(None)
def images(p,mask):
    if not mask:return (0,)
    ids=[i for i in range(17) if mask>>i&1]
    vals=np.bitwise_or.reduce(M[p][:,ids],axis=1)
    if not vals.min():return (0,)
    return minimal(np.unique(vals).tolist())
families=[];reg={}
def add(f):
    if f not in reg:reg[f]=len(families);families.append(f)
    return reg[f]
@lru_cache(None)
def step(fid,p):
    chunks=[]
    for m in families[fid]:
        ys=images(p,m)
        if ys==(0,):return add((0,))
        chunks.extend(ys)
    return add(minimal(chunks))
dp=np.array([[add((1<<j,))] for j in range(17)],np.int32)
for l in range(1,6):
    ids=np.unique(dp)
    go=np.zeros((len(families),17),np.int32)
    for i in ids:go[i]=[step(int(i),p) for p in range(17)]
    dp=go[dp].reshape(17,-1)
    print("path length",l,"distinct reach antichains",len(np.unique(dp)),
          "total subset-image queries",images.cache_info().currsize,flush=True)
endpoint=np.array([__import__("functools").reduce(int.__and__,f) for f in families],np.uint32)
W=np.zeros(17**5,bool)
for i in range(17):W|=(endpoint[dp[i]]&(1<<i))!=0
W=W.reshape((17,)*5)
print("common anchor at specified cut",int(W.sum()))
W=np.logical_or.reduce([W.transpose(tuple((j+k)%5 for j in range(5))) for k in range(5)])
W|=W.transpose(4,3,2,1,0).copy()
swap=[P.index((b,a,c,d)) for a,b,c,d in P]
assert np.array_equal(W,W[np.ix_(swap,swap,swap,swap,swap)])
print("certified universal pentagon external words",int(W.sum()),"of",17**5,flush=True)
F=W.copy()
for ax in range(5):
    for i,j in np.argwhere(D):
        if i==j:continue
        s=[slice(None)]*5;s[ax]=i;t=s[:];t[ax]=j
        F[tuple(t)]&=~W[tuple(s)]
        assert not np.any(W[tuple(s)]&~W[tuple(t)])
small=list(map(tuple,np.argwhere(F)))
def canon(q):
    return min(w[k:]+w[:k] for t in (q,tuple(swap[i] for i in q))
               for w in (t,t[::-1]) for k in range(5))
reps=sorted(set(canon(q) for q in small))
print("minimal sufficient words",len(small),"dihedral/colour representatives",len(reps))
caps=base64.b85encode(zlib.compress(np.array(reps,np.uint8).tobytes(),9)).decode()
print("PENTAGON_MINIMUM_WORD_REPS",caps,flush=True)

# The emitting pentagon sees the other pentagon in star order: spoke i
# at outside position i meets inside position 3*i mod 5. Profile words
# below are in OUTSIDE cycle order. Verify actual mixed emitting sides.
suff=[tuple(q[3*i%5] for i in range(5)) for q in small]
rng=np.random.default_rng(7441)
order=rng.permutation(len(suff))
suff=[suff[i] for i in order]
@lru_cache(None)
def transfer(i,p):
    ok=D[p].astype(bool)
    return (X[i][:,:,ok].max(axis=2)@E)>0
def witness(sel):
    for idx,word in enumerate(suff,1):
        mats=[transfer(i,p) for i,p in zip(sel,word)]
        a=mats[0]
        for b in mats[1:]:
            a=a@b
            if not a.any():break
        if a.trace():return idx
    return 0
sels=[(i,)*5 for i in range(40)]+[tuple(map(int,rng.integers(0,160,5))) for _ in range(180)]
stat=[witness(s) for s in sels]
print("hard emitting pentagons:",len(stat)-stat.count(0),"of",len(stat),
      "have a universally completable spoke word; max patterns scanned for success",max(stat))
print("first missed actual five-lobe choices",[[origin[i] for i in s] for s,n in zip(sels,stat) if not n][:3])
print("seconds",round(time.monotonic()-start,1))
```
