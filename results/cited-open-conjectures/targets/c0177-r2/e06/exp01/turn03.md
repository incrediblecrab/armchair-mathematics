```python
import base64, gzip, json, shutil, subprocess, tempfile, time, zlib
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher

# Runs do not share files. Regenerate the pool and print the minimal
# representatives themselves, so the next run needs only stdout.
start = time.monotonic()
def g6(h):
    return nx.to_graph6_bytes(h, header=False).strip().decode()

def generate():
    geng = shutil.which("geng") or shutil.which("nauty-geng")
    if geng:
        return [s.decode() for n in range(4,15,2) for s in
                subprocess.check_output([geng,"-cq","-d3","-D3",str(n)]).splitlines()]
    prev = [((0,1),)*3, ((0,0),(0,1),(1,1))]
    out = []
    for n in range(4,15,2):
        x,y = n-2,n-1
        buckets,cur,seen_labels = defaultdict(list),[],set()
        def register(edges):
            edges = tuple(sorted((min(a,b),max(a,b)) for a,b in edges))
            if edges in seen_labels:
                return
            seen_labels.add(edges)
            cnt = Counter(edges)
            h = nx.Graph()
            h.add_nodes_from(range(n))
            h.add_edges_from((a,b,{"m":m}) for (a,b),m in cnt.items())
            pre = {}
            for v,ds in nx.all_pairs_shortest_path_length(h):
                shells = Counter(ds.values())
                pre[v] = hash((tuple(shells[i] for i in range(len(shells))),
                               h.has_edge(v,v),tuple(sorted(e["m"] for e in h[v].values()))))
            tag = {v:hash((pre[v],tuple(sorted((e["m"],pre[u]) for u,e in h[v].items()))))
                   for v in h}
            nx.set_node_attributes(h,tag,"t")
            key = tuple(sorted(tag.values()))
            if any(GraphMatcher(h,b,node_match=lambda a,b:a["t"]==b["t"],
                                edge_match=lambda a,b:a["m"]==b["m"]).is_isomorphic()
                   for b in buckets[key]):
                return
            buckets[key].append(h)
            cur.append(edges)
            if len(cnt)==len(edges) and all(a!=b for a,b in edges):
                out.append(g6(h))
        for E in prev:
            if n<14:
                for a,b in set(E):
                    rest=list(E); rest.remove((a,b))
                    register(rest+[(a,x),(x,b),(x,y),(y,y)])
                    register(rest+[(a,x),(x,y),(x,y),(y,b)])
            if any(a==b for a,b in E) or len(E)-len(set(E))>2:
                continue
            seen=set()
            for i,j in combinations(range(len(E)),2):
                k=E[i],E[j]
                if k in seen:
                    continue
                seen.add(k)
                rest=[e for q,e in enumerate(E) if q not in (i,j)]
                if len(set(rest))!=len(rest):
                    continue
                (a,b),(c,d)=k
                register(rest+[(a,x),(x,b),(c,y),(y,d),(x,y)])
        prev=cur
    return out

codes=generate()
assert Counter(ord(s[0])-63 for s in codes)=={4:1,6:2,8:5,10:19,12:85,14:509}
print("621 small bases regenerated in",round(time.monotonic()-start,1),"seconds",flush=True)
rim=nx.cycle_graph(16)
rim.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
rows=["13524","02345","01345","01425","01235","01234"]
pent=nx.Graph()
pent.add_nodes_from(range(30))
for v,row in enumerate(rows):
    for i,w in enumerate(map(int,row)):
        pent.add_edge(5*v+i,5*v+(i+1)%5)
        pent.add_edge(5*v+i,5*w+rows[w].index(str(v)))
codes.extend([g6(rim),g6(pent)])

lines,meta=[],[]
for code in codes:
    h=nx.from_graph6_bytes(code.encode())
    cuts=set(nx.articulation_points(h))
    for v in h:
        ps=sorted(h[v])
        if v in cuts or any(h.has_edge(a,b) for a,b in combinations(ps,2)):
            continue
        rem=sorted(set(h)-{v})
        ix={u:i for i,u in enumerate(rem)}
        adj=[sum(1<<ix[y] for y in h[x] if y!=v) for x in rem]
        odd=[]
        if len(h)==30:
            for k in range(0,30,5):
                block=set(range(k,k+5))
                if v not in block:
                    assert all(d==2 for _,d in h.subgraph(block).degree())
                    assert nx.is_connected(h.subgraph(block))
                    odd.append(sum(1<<ix[u] for u in block))
        lines.append(" ".join(map(str,[len(rem),*(ix[u] for u in ps),*adj,len(odd),*odd])))
        meta.append((code,v))
print("eligible labelled deletions by base order:",dict(sorted(Counter(ord(s[0])-63 for s,v in meta).items())),flush=True)

src=r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
using namespace std;
using M=uint32_t;
int n,p[3],nc;
M full,nb[32],n2[32],n3[32],cy[16];
array<unsigned char,615> tab;
M lo(M x){return x&-x;}
int ix(M x){return __builtin_ctz(x);}
M nextto(M s){
  M out=0;
  while(s){M v=lo(s);s-=v;out|=nb[ix(v)];}
  return out;
}
void residual(M A,M B){
  for(int j=0;j<nc;j++)if(!(cy[j]&(A|B)))return;
  M U=full&~(A|B), unseen=U, sides=0, flips[3];
  M ports=(1u<<p[0])|(1u<<p[1])|(1u<<p[2]);
  int nf=0, a[3],b[3];
  while(unseen){
    M front=lo(unseen),comp=0,side=0;
    bool odd=false;
    while(front){
      M adj=nextto(front);
      if(adj&front)return;
      if(odd)side|=front;
      comp|=front;
      front=adj&U&~comp;
      odd=!odd;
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
    M ones=sides;
    for(int j=0;j<nf;j++)if(m&(1<<j))ones^=flips[j];
    int k=0;
    for(int j=0;j<3;j++){
      int t=!a[j]?12+b[j]-1:(!b[j]?15+a[j]-1:
              6*int((ones>>p[j])&1u)+3*(a[j]-1)+b[j]-1);
      k=17*k+t;
    }
    tab[k>>3]|=1u<<(k&7);
  }
}
void asets(M A,M avail,M B){
  residual(A,B);
  while(avail){M v=lo(avail);avail-=v;asets(A|v,avail&~n2[ix(v)],B);}
}
void bsets(M B,M avail){
  asets(0,full&~B,B);
  while(avail){M v=lo(avail);avail-=v;bsets(B|v,avail&~n3[ix(v)]);}
}
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  while(cin>>n>>p[0]>>p[1]>>p[2]){
    full=(1u<<n)-1;
    for(int i=0;i<n;i++)cin>>nb[i];
    cin>>nc;
    for(int i=0;i<nc;i++)cin>>cy[i];
    for(int i=0;i<n;i++){
      n2[i]=nb[i]|nextto(nb[i])|(1u<<i);
      n3[i]=n2[i]|nextto(n2[i]);
    }
    tab.fill(0);bsets(0,full);
    cout.write(reinterpret_cast<const char*>(tab.data()),tab.size());
  }
}
"""
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    (path/"t.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",str(path/"t.cpp"),
                    "-o",str(path/"t")],check=True)
    raw=subprocess.run([str(path/"t")],input=("\n".join(lines)+"\n").encode(),
                       stdout=subprocess.PIPE,check=True).stdout
assert len(raw)==615*len(meta)
tables=[int.from_bytes(raw[i:i+615],"little") for i in range(0,len(raw),615)]
assert all(t and t.bit_length()<=4913 for t in tables)
print("exact joint profile tables computed at",round(time.monotonic()-start,1),"seconds",flush=True)

# Independent enumeration by vertex colours, not residual bipartitions.
for (code,v),t in zip(meta,tables):
    if ord(code[0])-63!=10:
        continue
    h=nx.from_graph6_bytes(code.encode())
    if not nx.is_isomorphic(h,nx.petersen_graph()):
        continue
    ps=sorted(h[v])
    h.remove_node(v)
    order=sorted(h)
    D=dict(nx.all_pairs_shortest_path_length(h))
    R=(1,1,2,3)
    col={}
    def direct(i):
        if i==len(order):
            k=0
            for u in ps:
                a,b=(min([R[c]]+[D[u][w] for w in order if col[w]==c]) for c in (2,3))
                x=12+b-1 if a==0 else 15+a-1 if b==0 else 6*col[u]+3*(a-1)+b-1
                k=17*k+x
            return 1<<k
        u=order[i]; out=0
        for c in range(4):
            if all(cc!=c or D[u][w]>R[c] for w,cc in col.items()):
                col[u]=c
                out|=direct(i+1)
                del col[u]
        return out
    assert direct(0)==t
    print("Petersen deletion: independent exact match,",t.bit_count(),"triples",flush=True)
    break
else:
    raise AssertionError("missing Petersen")

reps={}
for m,t in zip(meta,tables):
    reps.setdefault(t,m)
for n in sorted(set(ord(s[0])-63 for s,v in meta)):
    sizes=[t.bit_count() for (code,v),t in zip(meta,tables) if ord(code[0])-63==n]
    print("order",n,"attainable-triple range",min(sizes),max(sizes))
def orbit(t):
    x=np.unpackbits(np.frombuffer(t.to_bytes(615,"little"),dtype=np.uint8),
                    count=4913,bitorder="little").reshape(17,17,17)
    return {int.from_bytes(np.packbits(x.transpose(p).ravel(),bitorder="little").tobytes(),"little")
            for p in permutations(range(3))}
mins=[]
minimal_reps=[]
all_labelled=set()
for t in sorted(reps,key=lambda t:(t.bit_count(),t)):
    if t in all_labelled:
        continue
    orb=orbit(t)
    all_labelled.update(orb)
    if any((u&t)==u for u in mins):
        continue
    mins.extend(orb)
    minimal_reps.append(reps[t])
assert all(any(u&t==u for u in mins) for t in reps)
print("exact distinct labelled tables",len(all_labelled),"inclusion-minimal",len(mins),
      "minimal up to port order",len(minimal_reps))
print("minimal counts by base order",dict(sorted(Counter(ord(s[0])-63 for s,v in minimal_reps).items())))
capsule=zlib.compress(json.dumps(minimal_reps,separators=(",",":")).encode(),9)
print("MINIMAL_GRAPH6_ROOT_CAPSULE",base64.b85encode(capsule).decode())
```
