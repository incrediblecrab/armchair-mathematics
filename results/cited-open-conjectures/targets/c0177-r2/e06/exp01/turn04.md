```python
import base64, json, shutil, subprocess, tempfile, time, zlib
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher

start=time.monotonic()
def g6(h):
    return nx.to_graph6_bytes(h,header=False).strip().decode()

def small_bases():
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
            if edges in labels: return
            labels.add(edges)
            cnt=Counter(edges)
            h=nx.Graph()
            h.add_nodes_from(range(n))
            h.add_edges_from((a,b,{"m":m}) for (a,b),m in cnt.items())
            pre={}
            for v,ds in nx.all_pairs_shortest_path_length(h):
                shells=Counter(ds.values())
                pre[v]=hash((tuple(shells[i] for i in range(len(shells))),
                             h.has_edge(v,v),tuple(sorted(e["m"] for e in h[v].values()))))
            tag={v:hash((pre[v],tuple(sorted((e["m"],pre[u]) for u,e in h[v].items())))) for v in h}
            nx.set_node_attributes(h,tag,"t")
            key=tuple(sorted(tag.values()))
            if any(GraphMatcher(h,b,node_match=lambda a,b:a["t"]==b["t"],
                                edge_match=lambda a,b:a["m"]==b["m"]).is_isomorphic()
                   for b in buckets[key]): return
            buckets[key].append(h)
            cur.append(edges)
            if len(cnt)==len(edges) and all(a!=b for a,b in edges): out.append(g6(h))
        for E in prev:
            if n<14:
                for a,b in set(E):
                    rest=list(E); rest.remove((a,b))
                    add(rest+[(a,x),(x,b),(x,y),(y,y)])
                    add(rest+[(a,x),(x,y),(x,y),(y,b)])
            if any(a==b for a,b in E) or len(E)-len(set(E))>2: continue
            seen=set()
            for i,j in combinations(range(len(E)),2):
                k=E[i],E[j]
                if k in seen: continue
                seen.add(k)
                rest=[e for q,e in enumerate(E) if q not in (i,j)]
                if len(set(rest))!=len(rest): continue
                (a,b),(c,d)=k
                add(rest+[(a,x),(b,x),(c,y),(d,y),(x,y)])
        prev=cur
    return out

# Recover all seven sharp pentagon bases, not just the published example.
def canon(cyc):
    i=cyc.index(min(cyc))
    cyc=cyc[i:]+cyc[:i]
    return min(cyc,cyc[:1]+cyc[:0:-1])

cycles=[sorted({canon(c) for c in permutations(set(range(6))-{v})}) for v in range(6)]
pw=[12**i for i in range(6)]
act=np.zeros((720,6,12),dtype=np.int32)
for j,f in enumerate(permutations(range(6))):
    for v in range(6):
        act[j,v]=[pw[f[v]]*cycles[f[v]].index(canon(tuple(f[w] for w in c))) for c in cycles[v]]
def has_six_hits(rows):
    # The ten states at v are a deleted position and an orientation of the remaining P4.
    opts=[tuple(-1 if i==d else ((i-d-1)%5%2)^bit for i in range(5))
          for d in range(5) for bit in (0,1)]
    allow={}
    for v,u in combinations(range(6),2):
        a,b=rows[v].index(u),rows[u].index(v)
        allow[v,u]=[sum(1<<j for j,t in enumerate(opts) if s[a]<0 or t[b]<0 or s[a]!=t[b])
                    for s in opts]
    def visit(v,ds):
        if v==6: return True
        d=ds[v]
        while d:
            bit=d&-d; d-=bit; i=bit.bit_length()-1
            rest=ds[:]
            for u in range(v+1,6):
                rest[u]&=allow[v,u][i]
                if not rest[u]: break
            else:
                if visit(v+1,rest): return True
        return False
    return visit(0,[1023]*6)

seen=np.zeros(12**6,dtype=bool)
sharp=[]; orbits=weight=0
for k in range(len(seen)):
    if seen[k]: continue
    ids=[k//m%12 for m in pw]
    orb=sum(act[:,v,t] for v,t in enumerate(ids))
    seen[orb]=True
    orbits+=1
    rows=[cycles[v][t] for v,t in enumerate(ids)]
    if not has_six_hits(rows):
        weight+=len(set(orb))
        h=nx.Graph(); h.add_nodes_from(range(30))
        for v,row in enumerate(rows):
            for i,w in enumerate(row):
                h.add_edge(5*v+i,5*v+(i+1)%5)
                h.add_edge(5*v+i,5*w+rows[w].index(v))
        sharp.append(g6(h))
assert (orbits,len(sharp),weight)==(4348,7,2664)
print("Recovered seven sharp pentagon bases:",orbits,"orbits,",weight,"labelled sharp choices",flush=True)

codes=small_bases()
assert Counter(ord(s[0])-63 for s in codes)=={4:1,6:2,8:5,10:19,12:85,14:509}
rim=nx.cycle_graph(16)
rim.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
codes += [g6(rim)]+sharp
meta=[]; lines=[]
for s in codes:
    h=nx.from_graph6_bytes(s.encode())
    cuts=set(nx.articulation_points(h))
    for v in h:
        ps=sorted(h[v])
        if v in cuts or any(h.has_edge(a,b) for a,b in combinations(ps,2)): continue
        rem=sorted(set(h)-{v}); ix={u:i for i,u in enumerate(rem)}
        adj=[sum(1<<ix[y] for y in h[x] if y!=v) for x in rem]
        odd=[] if len(h)!=30 else [sum(1<<ix[u] for u in range(k,k+5))
                                   for k in range(0,30,5) if v not in range(k,k+5)]
        meta.append((s,v))
        lines.append(" ".join(map(str,[len(rem),*(ix[u] for u in ps),*adj,len(odd),*odd])))
print("Full pool, eligible roots by order:",sorted(Counter(ord(s[0])-63 for s,v in meta).items()),flush=True)
src=r"""
#include <array>
#include <cstdint>
#include <iostream>
using namespace std;
using M=uint32_t;
int n,p[3],nc; M full,nb[32],n2[32],n3[32],cy[8],ports;
array<unsigned char,615> tab;
M lo(M x){return x&-x;}
int ix(M x){return __builtin_ctz(x);}
M nextto(M s){M out=0;while(s){M v=lo(s);s-=v;out|=nb[ix(v)];}return out;}
void residual(M A,M B){
  for(int j=0;j<nc;j++)if(!(cy[j]&(A|B)))return;
  M U=full&~(A|B), unseen=U, sides=0, flips[3];
  int nf=0,a[3],b[3];
  while(unseen){
    M front=lo(unseen),comp=0,side=0;bool odd=false;
    while(front){
      M adj=nextto(front);if(adj&front)return;
      if(odd)side|=front;comp|=front;front=adj&U&~comp;odd=!odd;
    }
    unseen&=~comp;sides|=side;
    if(comp&ports)flips[nf++]=comp&ports;
  }
  for(int j=0;j<3;j++){
    int u=p[j]; M bit=1u<<u;
    a[j]=(A&bit)?0:((A&nb[u])?1:2);
    b[j]=(B&bit)?0:((B&nb[u])?1:((B&n2[u])?2:3));
  }
  for(int m=0;m<(1<<nf);m++){
    M ones=sides;for(int j=0;j<nf;j++)if(m&(1<<j))ones^=flips[j];
    int k=0;
    for(int j=0;j<3;j++){
      int t=!a[j]?12+b[j]-1:(!b[j]?15+a[j]-1:6*int((ones>>p[j])&1u)+3*(a[j]-1)+b[j]-1);
      k=17*k+t;
    }
    tab[k>>3]|=1u<<(k&7);
  }
}
void asets(M A,M av,M B){
  residual(A,B);while(av){M v=lo(av);av-=v;asets(A|v,av&~n2[ix(v)],B);}
}
void bsets(M B,M av){
  asets(0,full&~B,B);while(av){M v=lo(av);av-=v;bsets(B|v,av&~n3[ix(v)]);}
}
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  while(cin>>n>>p[0]>>p[1]>>p[2]){
    full=(1u<<n)-1;ports=(1u<<p[0])|(1u<<p[1])|(1u<<p[2]);
    for(int i=0;i<n;i++)cin>>nb[i];cin>>nc;for(int i=0;i<nc;i++)cin>>cy[i];
    for(int i=0;i<n;i++){n2[i]=nb[i]|nextto(nb[i])|(1u<<i);n3[i]=n2[i]|nextto(n2[i]);}
    tab.fill(0);bsets(0,full);cout.write((char*)tab.data(),tab.size());
  }
}
"""
with tempfile.TemporaryDirectory() as td:
    path=Path(td); (path/"t.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"t.cpp"),"-o",str(path/"t")],check=True)
    raw=subprocess.run([str(path/"t")],input=("\n".join(lines)+"\n").encode(),
                       stdout=subprocess.PIPE,check=True).stdout
assert len(raw)==615*len(meta)
X=np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,615),axis=1,count=4913,
                bitorder="little").reshape(-1,17,17,17)
perms=list(permutations(range(3)))
R=(1,1,2,3)
P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
   for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
ok=np.array([[all(a+1+b>r for a,b,r in zip(x,y,R)) for y in P] for x in P])
def asint(x):
    return int.from_bytes(np.packbits(x.ravel(),bitorder="little").tobytes(),"little")
def reduce_tables(name,domain):
    # At both seam ends restrict the actual state to domain. Two states
    # are equivalent if they accept the same opposite states. A local
    # witness for a more permissive state also realizes a weaker contract.
    D=np.array(domain)
    E=ok[np.ix_(D,D)]
    classes={}
    for i,row in enumerate(E): classes.setdefault(tuple(row),[]).append(i)
    groups=list(classes.values())
    neigh=[sum(1<<j for j,t in enumerate(groups) if E[s[0],t[0]]) for s in groups]
    m=len(groups)
    support=[[domain[k] for j,t in enumerate(groups) if neigh[i]&~neigh[j]==0 for k in t]
             for i in range(m)]
    def translate(xx,axis):
        return np.stack([np.maximum.reduce(np.take(xx,g,axis=axis),axis=axis) for g in support],axis=axis)
    reps={}
    for st in range(0,len(X),96):
        Y=X[st:st+96]
        for ax in (1,2,3): Y=translate(Y,ax)
        for i,y in enumerate(Y): reps.setdefault(asint(y),meta[st+i])
    mask=(1<<(m**3))-1
    common=mask
    def orbit(t):
        a=np.unpackbits(np.frombuffer(t.to_bytes((m**3+7)//8,"little"),np.uint8),
                        count=m**3,bitorder="little").reshape(m,m,m)
        return {asint(a.transpose(p)) for p in perms}
    all_orbits=set(); mins=[]; roots=[]
    for t in sorted(reps,key=lambda t:(t.bit_count(),t)):
        if t in all_orbits: continue
        orb=orbit(t); all_orbits.update(orb)
        for u in orb: common&=u
        if not t or any(u&t==u for u in mins): continue
        mins.extend(orb); roots.append(reps[t])
    print(name,"state classes",[[domain[k] for k in t] for t in groups],"seam neighbour masks",neigh)
    print(name,"distinct labelled tables",len(all_orbits),"empty present",0 in reps,
          "minimal NONEMPTY labelled",len(mins),"up to port order",len(roots),
          "common triples",common.bit_count(),flush=True)
    if 0 in reps: print("empty example",reps[0])
    if len(roots)<=100: print(name,"minimal root representatives",json.dumps(roots,separators=(",",":")))
    if name=="ordinary":
        print("ordinary minimal NONEMPTY tables in hex (all labelled):",[hex(t) for t in sorted(mins)])
    if len(roots)>100:
        print(name,"first 12 minimal root representatives",roots[:12])
    assert all(t==0 or any(u&t==u for u in mins) for t in reps)
    return common
for name,d in [("ordinary",range(12)),("no-B",range(15)),("full",range(17))]:
    reduce_tables(name,list(d))
print("seconds",round(time.monotonic()-start,1))
```
