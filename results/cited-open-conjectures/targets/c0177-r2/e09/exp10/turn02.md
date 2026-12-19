```python
import itertools as it
import subprocess, tempfile
from pathlib import Path
from collections import Counter
import networkx as nx
import numpy as np

R=(1,1,2,3)
C=nx.Graph()
for cyc in [(0,3,9,2,1,8),(4,7,12),(5,6,13)]:
    nx.add_cycle(C,cyc)
C.add_edges_from([(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)])
cp=(1,8,3,9)
rows=[tuple(map(int,s)) for s in ("0123","0213","0312","0132")]
names=["13","14","15","23","24","25","35","45"]
Q=nx.Graph()
Q.add_edges_from((u,v) for u,v in it.combinations(range(8),2) if not set(names[u])&set(names[v]))
qp=(6,7,2,5)
assert not Q.subgraph(qp).number_of_edges()
ce=[(k,l) for k,l in it.combinations(range(4),2) if C.has_edge(cp[k],cp[l])]
assert ce==[(0,1),(2,3)]
def enum(g,ports):
    D=dict(nx.all_pairs_shortest_path_length(g))
    n=len(g)
    order=sorted(range(n),key=lambda u:-g.degree[u])
    x=[-1]*n
    earlier=[[tuple(v for v in order[:j] if D[u][v]<=r) for r in R] for j,u in enumerate(order)]
    def walk(j):
        if j==n:
            yield tuple(x),tuple(tuple(min([r]+[D[u][v] for v in range(n) if x[v]==c])
                                       for c,r in enumerate(R)) for u in ports)
        else:
            u=order[j]
            for c in range(4):
                if all(x[v]!=c for v in earlier[j][c]):
                    x[u]=c
                    yield from walk(j+1)
            x[u]=-1
    return list(walk(0))
qs,cs=enum(Q,qp),enum(C,cp)
ts=sorted({t for x,p in qs for t in p})
T=len(ts)
ct=np.array([[ts.index(t) for t in p] for x,p in qs],dtype=np.int32)
n=len(qs)
print("core, cap, single-core-port profile counts",n,len(cs),T,flush=True)
assert n==108
perms=list(it.permutations(range(4)))
autos={tuple(qp.index(a[u]) for u in qp) for a in nx.algorithms.isomorphism.GraphMatcher(Q,Q).isomorphisms_iter()}
def orbit(p): return {tuple(a[k] for k in p) for a in autos}
reps=[p for p in perms if p==min(orbit(p))]
assert len(reps)==3 and all(len(orbit(p))==8 for p in reps)
print("core port order",tuple(names[k] for k in qp),"representatives cap-index -> port-index",reps,flush=True)

# LUT entries accept all four inputs with a SINGLE cap colouring.
def fits(p,t): return all(a+1+b>r for a,b,r in zip(p,t,R))
lut=np.zeros((T,)*4,dtype=np.bool_)
for p in {p for x,p in cs}:
    choices=[np.flatnonzero([fits(a,t) for t in ts]) for a in p]
    lut[np.ix_(*choices)]=True
strict=lut.copy()
onB=np.array([t[3]==0 for t in ts])
for k,l in ce:
    shape=lambda i: tuple(T if j==i else 1 for j in range(4))
    strict &= ~(onB.reshape(shape(k)) & onB.reshape(shape(l)))
print("cap LUT accepted inputs, before/after two-crossing checks",int(lut.sum()),int(strict.sum()),flush=True)
def packed(table):
    blocks=[]
    for row in rows:
        a=table.transpose(np.argsort(row)) # axes now in core order
        for l in range(4):
            b=np.packbits(np.take(a,ct[:,l],axis=3),axis=3,bitorder="little")
            buf=np.zeros((T,T,T,16),dtype=np.uint8)
            buf[:,:,:,:b.shape[3]]=b
            blocks.append(buf.tobytes())
    return b"".join(blocks)

cpp=r'''
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std;
struct W {uint64_t a,b;};
int main(int argc,char** argv){
 int T=atoi(argv[1]), n=atoi(argv[2]);
 vector<int> p(3*4),ct(n*4);
 if(fread(p.data(),4,p.size(),stdin)!=p.size() || fread(ct.data(),4,ct.size(),stdin)!=ct.size())return 2;
 size_t cube=T*T*T;
 vector<W> lut(16*cube);
 for(int mode=0;mode<2;mode++){
  if(fread(lut.data(),sizeof(W),lut.size(),stdin)!=lut.size())return 3;
  for(int id=0;id<81;id++){
   int rep[4],z=id;
   for(int j=3;j>=0;j--){rep[j]=z%3; z/=3;}
   // For each cap, offsets for each colouring of each of the first three cores.
   int off[4][3][128]; W* base[4];
   for(int i=0;i<4;i++){
    base[i]=&lut[(4*i+p[4*rep[3]+i])*cube];
    for(int j=0;j<3;j++)for(int x=0;x<n;x++)
     off[i][j][x]=ct[4*x+p[4*rep[j]+i]]*(j==0?T*T:(j==1?T:1));
   }
   long long cnt=0; int wit[4]={-1,-1,-1,-1};
   for(int x=0;x<n;x++)for(int y=0;y<n;y++){
    W* a[4]; for(int i=0;i<4;i++)a[i]=base[i]+off[i][0][x]+off[i][1][y];
    for(int v=0;v<n;v++){
     W h=a[0][off[0][2][v]], k=a[1][off[1][2][v]], m=a[2][off[2][2][v]], s=a[3][off[3][2][v]];
     uint64_t lo=h.a&k.a&m.a&s.a, hi=h.b&k.b&m.b&s.b;
     cnt+=__builtin_popcountll(lo)+__builtin_popcountll(hi);
     if(wit[0]<0 && (lo|hi)){wit[0]=x;wit[1]=y;wit[2]=v;wit[3]=lo?__builtin_ctzll(lo):64+__builtin_ctzll(hi);}
    }
   }
   printf("%d %d %lld %d %d %d %d\n",mode,id,cnt,wit[0],wit[1],wit[2],wit[3]);
  }
 }
}
'''
with tempfile.TemporaryDirectory(prefix="corejoin-") as tmp:
    f=Path(tmp)/"join.cpp"; exe=Path(tmp)/"join"
    f.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(f),"-o",str(exe)],check=True)
    data=np.array(reps,dtype=np.int32).tobytes()+ct.tobytes()+packed(lut)+packed(strict)
    output=subprocess.run([str(exe),str(T),str(n)],input=data,stdout=subprocess.PIPE,check=True).stdout
answers={}
for line in output.splitlines():
    mode,idx,count,*w=map(int,line.split())
    answers[mode,idx]=(count,w)
def digits(idx): return [(idx//3**j)%3 for j in (3,2,1,0)]
counts=[answers[1,i][0] for i in range(81)]
diffs=[answers[0,i][0]-counts[i] for i in range(81)]
print("wirings",81*8**4,"ordered core tuples/wiring",n**4,
      "strict min/max",min(counts),max(counts),"wirings at min",counts.count(min(counts))*8**4,
      "total strict tuples over labelled wirings",sum(counts)*8**4,flush=True)
print("two-crossing exclusions: affected wirings, min/max lost tuples",sum(d>0 for d in diffs)*8**4,min(diffs),max(diffs),flush=True)
idx=counts.index(min(counts))
sigs=[reps[k] for k in digits(idx)]
print("first minimizer",sigs,"strict/relaxed",counts[idx],answers[0,idx][0],flush=True)

# Independent shortest-path verification of one complete joint extension.
G=nx.Graph()
for j in range(4):
    G.add_edges_from((8*j+u,8*j+v) for u,v in Q.edges)
for i,row in enumerate(rows):
    h=32+14*i
    G.add_edges_from((h+u,h+v) for u,v in C.edges)
    for k,j in enumerate(row):
        G.add_edge(h+cp[k],8*j+qp[sigs[j][i]])
assert len(G)==88 and nx.is_connected(G) and all(d==3 for u,d in G.degree())
if min(counts):
    selected=[qs[t] for t in answers[1,idx][1]]
    X=[c for x,p in selected for c in x]
    for i,row in enumerate(rows):
        inputs=[selected[j][1][sigs[j][i]] for j in row]
        assert all(inputs[k][3] or inputs[l][3] for k,l in ce)
        X.extend(next(x for x,p in cs if all(fits(a,t) for a,t in zip(p,inputs))))
    D=dict(nx.all_pairs_shortest_path_length(G))
    mins=[min(D[u][v] for u,v in it.combinations(range(88),2) if X[u]==X[v]==c) for c in range(4)]
    assert all(v>r for v,r in zip(mins,R))
    print("intact minimizer colouring and minima",''.join(map(str,X)),mins)
else:
    print("ZERO representatives",[digits(i) for i in range(81) if counts[i]==0])
```
