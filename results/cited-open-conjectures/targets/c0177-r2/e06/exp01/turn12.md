```python
import base64, itertools as it, shutil, subprocess, tempfile, time, zlib
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver

# Separate the two packing-distance coordinates from the two independent
# colours. Fixed A/B seam demands need NOT fix any ordinary colours.
# A lobe then has only four possible relative ordinary-bit patterns:
# its three bits modulo simultaneous complement. A nonordinary port can
# be assigned either bit. Opposite bits at a seam suffice and are exact.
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
with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/"t.cpp").write_text(src)
    subprocess.run(["c++","-O3",str(path/"t.cpp"),"-o",str(path/"t")],check=True)
    raw=subprocess.run([str(path/"t")],input=("\n".join(lines)+"\n").encode(),
                       stdout=subprocess.PIPE,check=True).stdout
assert len(raw)==615*len(meta) and len(meta)==5638
X=np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,615),axis=1,count=4913,
                bitorder="little").reshape(-1,17,17,17)
perms=list(it.permutations(range(3)))
unique={}
for p in perms:
    y=X.transpose((0,)+tuple(1+j for j in p))
    pack=np.packbits(y.reshape(len(y),-1),axis=1,bitorder="little")
    for j,k in enumerate(pack):unique.setdefault(k.tobytes(),(*meta[j],p))
keys=sorted(unique,key=lambda k:(int.from_bytes(k,"little").bit_count(),k))
origin=[unique[k] for k in keys];N=len(keys)
X=np.unpackbits(np.frombuffer(b"".join(keys),np.uint8).reshape(-1,615),
                axis=1,count=4913,bitorder="little").reshape(-1,17,17,17)
P=[(c,a,b) for c in range(4) for a in ([0] if c==2 else [1,2])
   for b in ([0] if c==3 else [1,2,3])]
Q=list(it.product(range(3),range(4)))
support=[[[i for i,(c,x,y) in enumerate(P) if (c==bit or c>=2) and x>=a and y>=b]
          for a,b in Q] for bit in (0,1)]
def tr(y,axis,bit):
    shape=list(y.shape);shape.pop(axis)
    return np.stack([np.take(y,g,axis=axis).max(axis=axis) if g else np.zeros(shape,np.uint8)
                     for g in support[bit]],axis=axis)
Y=np.zeros((N,12,12,12),np.uint8)
for st in range(0,N,128):
    y=tr(X[st:st+128],1,0)
    for a in (0,1):
        ya=tr(y,2,a)
        for b in (0,1):Y[st:st+128]|=tr(ya,3,b)<<(2*a+b)
del X
Y=Y.reshape(N,1728)
exists=np.zeros((1728,16),bool)
rep=np.full((1728,16),-1,int)
for m in range(16):
    z=(Y==m)
    exists[:,m]=z.any(axis=0);rep[:,m]=z.argmax(axis=0)
families=[tuple(m for m in range(16) if x[m] and not any(x[s] and (s&m)==s for s in range(m)))
          for x in exists]
assert all(families)
bits=lambda x:int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
small=np.array([sum(1<<m for m in f) for f in families],dtype="<u2")
print("parity antichains",len(set(families)),"cardinalities",dict(Counter(map(len,families))),
      "full-pool signature",base64.b85encode(zlib.compress(small.tobytes(),9)).decode(),flush=True)
def forbidden(y):
    bad=(~y).reshape((3,4)*3);f=bad.copy()
    for ax in range(6):
        sl=[slice(None)]*6;sl[ax]=slice(1,None)
        pr=sl[:];pr[ax]=slice(None,-1)
        f[tuple(sl)]&=~bad[tuple(pr)]
    return [tuple(5*(j//2)+2*(j%2)+int(k)-1 for j,k in enumerate(row) if k)
            for row in np.argwhere(f)]
@lru_cache(None)
def nogood(i,pat):return forbidden((Y[i]&(1<<pat))!=0)
def experiment(name,g,limit):
    deadline=time.monotonic()+limit;n=len(g)
    edges=sorted(tuple(sorted(e)) for e in g.edges);ne=[sorted(g[u]) for u in g];m=len(edges)
    def ix(u,v):return edges.index((min(u,v),max(u,v)))
    def thr(u,v,c,k):
        off=5*ix(u,v)+2*c
        return off+k if u<v else -(off+(2+c)+1-k)
    coords=[[thr(u,v,c,k) for v in ne[u] for c in range(2) for k in range(1,3+c)] for u in g]
    base=[]
    for i in range(m):
        for c in range(2):
            off=5*i+2*c
            base.extend([-(off+k+1),off+k] for k in range(1,2+c))
    # Enumerate just the global ordinary bit assignments modulo complement.
    a=np.arange(1<<(m-1),dtype=np.int32);total=len(a);ALL=(1<<total)-1
    choices=[]
    for u in g:
        z=[((a>>ix(u,v))&1)^int(u>v) for v in ne[u]]
        pat=2*(z[0]^z[1])+(z[0]^z[2])
        choices.append([bits(((mm>>pat)&1)!=0) for mm in range(16)])
    def obstruction(ds):
        order=sorted(range(n),key=lambda u:(min(x.bit_count() for x in families[ds[u]]),
                                            len(families[ds[u]])))
        guaranteed=[ALL]*(n+1)
        for j in reversed(range(n)):
            u=order[j];mask=guaranteed[j+1]
            for t in families[ds[u]]:mask&=choices[u][t]
            guaranteed[j]=mask
        memo=set()
        def rec(j,mk):
            if mk&guaranteed[j] or (j,mk) in memo:return None
            if j==n:return []
            u=order[j];branches=sorted(((mk&choices[u][t],t) for t in families[ds[u]]),
                                        key=lambda x:x[0].bit_count())
            for nxt,t in branches:
                tail=rec(j+1,nxt)
                if tail is not None:return [(u,t)]+tail
            memo.add((j,mk))
            return None
        bad=rec(0,ALL)
        if bad is None:return None
        ans=[None]*n;w=ALL
        for u,t in bad:ans[u]=int(rep[ds[u],t]);w&=choices[u][t]
        assert w==0 and None not in ans
        return ans
    def read(model):
        model=set(model);rows=[]
        for a in coords:
            row=[]
            for j in range(3):
                row.append(4*sum(l in model for l in a[5*j:5*j+2])+
                           sum(l in model for l in a[5*j+2:5*j+5]))
            rows.append(row)
        for u,v in edges:
            assert rows[u][ne[u].index(v)]+rows[v][ne[v].index(u)]==11
        return [144*x+12*y+z for x,y,z in rows]
    def xor(s,x,y,t):
        s.append_formula([[x,y,-t],[-x,-y,-t],[x,-y,t],[-x,y,t]])
    with Solver(name="g4",bootstrap_with=base) as s:
        top=5*m
        for u in g:
            for a in forbidden(np.array([0 not in f for f in families])):
                s.add_clause([-coords[u][j] for j in a])
        guards={}
        for size in (2,3,4):
            top+=1;guards[size]=top
            for u in g:
                for a in forbidden(np.array([all(z.bit_count()>=size for z in f) for f in families])):
                    s.add_clause([-top]+[-coords[u][j] for j in a])
        rank=4;scenarios=0;used=set()
        while time.monotonic()<deadline:
            s.conf_budget(18000)
            sat=s.solve_limited(assumptions=[guards[rank]] if rank>1 else [])
            if sat is None:continue
            if not sat:
                print(name,"no universal demands at minimum parity-domain size",rank,
                      "already excluded by",scenarios,"real mixtures",flush=True)
                rank-=1
                if rank==0:return
                continue
            ds=read(s.get_model())
            sel=obstruction(ds)
            if sel is None:
                rows=[(d//144,d//12%12,d%12) for d in ds]
                print(name,"ALL MIXTURES CERTIFIED at fixed A/B demands; q index=4*A+B;",
                      "rows at sorted neighbours",rows,"local antichains",[families[d] for d in ds],
                      "full table choices",N**n,flush=True)
                return
            assert tuple(sel) not in used
            used.add(tuple(sel));scenarios+=1
            es=list(range(top+1,top+m+1));top+=m
            for u,i in enumerate(sel):
                l=[es[ix(u,v)]*(1 if u<v else -1) for v in ne[u]]
                aa,bb=top+1,top+2;top+=2
                xor(s,l[0],l[1],aa);xor(s,l[0],l[2],bb)
                for pat in range(4):
                    off=[-aa if pat&2 else aa,-bb if pat&1 else bb]
                    for cs in nogood(i,pat):
                        s.add_clause(off+[-coords[u][j] for j in cs])
            if scenarios in (1,10,100,1000):
                print(name,"shared demand candidates refuted",scenarios,"rank",rank,flush=True)
        print(name,"budget, not exhausted;",scenarios,"distinct actual mixtures constrained",flush=True)
for nm,g in [("prism",nx.circular_ladder_graph(3)),("Petersen",nx.petersen_graph())]:
    experiment(nm,g,92)
print("elapsed",round(time.monotonic()-start,1))
```
