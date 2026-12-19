```python
import itertools as it
import subprocess, tempfile
from pathlib import Path
import numpy as np
import networkx as nx
from pysat.solvers import Solver

R=(1,1,2,3)
CP=(1,3,8,9)
C=nx.Graph()
for cycle in [(0,3,9,2,1,8),(4,7,12),(5,6,13)]:
    nx.add_cycle(C,cycle)
C.add_edges_from([(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)])
steps=(1,1,2,2)
def pent(d):
    return nx.Graph([(j,(j+d)%5) for j in range(5)])
def enumerate_piece(g,ports):
    n=len(g)
    D=dict(nx.all_pairs_shortest_path_length(g))
    order=sorted(range(n),key=lambda u:-g.degree[u])
    x=[-1]*n
    before=[[tuple(v for v in order[:j] if D[u][v]<=r) for r in R] for j,u in enumerate(order)]
    def walk(j):
        if j==n:
            yield tuple(x),tuple(tuple(min([r]+[D[u][v] for v in range(n) if x[v]==c]) for c,r in enumerate(R)) for u in ports)
        else:
            u=order[j]
            for c in range(4):
                if all(x[v]!=c for v in before[j][c]):
                    x[u]=c
                    yield from walk(j+1)
            x[u]=-1
    return list(walk(0))
pc={d:sorted(enumerate_piece(pent(d),range(5)),key=lambda z:(3 in z[0],z[0])) for d in set(steps)}
types=sorted({t for row in pc.values() for _,p in row for t in p})
T=len(types)
ct=np.array([[[types.index(t) for t in p] for _,p in pc[d]] for d in steps],dtype=np.uint8)
assert ct.shape==(4,80,5) and all(sum(3 not in x for x,p in row)==10 for row in pc.values())
first=np.array([x<tuple(1-c if c<2 else c for c in x) for x,p in pc[1]],dtype=np.uint8)
assert first.sum()==40
caps=enumerate_piece(C,CP)
lut=np.zeros((T,)*4,np.uint8)
for p in {p for _,p in caps}:
    bs=[k for k in range(4) if p[k][3]==0]
    assert len(bs)<=1
    opt=1<<bs[0] if bs else 16
    choices=[np.flatnonzero([all(a+1+b>r for a,b,r in zip(v,t,R)) for t in types]) for v in p]
    lut[np.ix_(*choices)] |= opt
lut[(lut&16)!=0]=16
bport=np.array([t[3]==0 for t in types])
for k,l in it.combinations(range(4),2):
    if C.has_edge(CP[k],CP[l]):
        def mask(i): return bport.reshape(tuple(T if h==i else 1 for h in range(4)))
        lut[mask(k)&mask(l)&np.ones((T,)*4,dtype=bool)]=0
autos={tuple(CP.index(a[u]) for u in CP) for a in nx.isomorphism.GraphMatcher(C,C).isomorphisms_iter()}
perms=list(it.permutations(range(4)))
def orb(p): return {tuple(a[k] for k in p) for a in autos}
reps=[p for p in perms if p==min(orb(p))]
assert len(reps)==6 and all(len(orb(p))==4 for p in reps)
fixed=[tuple((i+j)%4 for i in range(4)) for j in range(3)]
spec=list(enumerate(fixed))+[(j,p) for j in (3,4) for p in reps]
print("unrestricted pentagon join:",T,"port types;",len(reps)**2,"wiring representatives x 16;",80**4,"tuples/wiring",flush=True)

cpp=r'''
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std;
const int P3=17*17*17, P4=17*P3, P5=17*P4;
int adj[4][5];
bool feasible(int j,const int* opt,int* used){
 if(j==5)return true;
 if(opt[j]==16)return feasible(j+1,opt,used);
 for(int i=0;i<4;i++)if((opt[j]&(1<<i)) && !(adj[i][j]&used[i])){
  used[i]|=1<<j;
  if(feasible(j+1,opt,used))return true;
  used[i]^=1<<j;
 }
 return false;
}
int main(int argc,char** argv){
 int T=atoi(argv[1]); uint8_t ct[4][80][5],first[80];
 size_t stride=size_t(T)*T*T*80;
 vector<uint8_t> tables(15*stride);
 if(fread(ct,1,sizeof(ct),stdin)!=sizeof(ct) || fread(first,1,80,stdin)!=80 ||
    fread(tables.data(),1,tables.size(),stdin)!=tables.size())return 2;
 for(int i=0;i<4;i++)for(int j=0;j<5;j++){
  int d=i<2?1:2;
  adj[i][j]=(1<<((j+d)%5))|(1<<((j+5-d)%5));
 }
 vector<uint16_t> tab(P5);
 for(int key=0;key<P5;key++){
  int o[5],k=key,used[4]={};bool nz=true;
  for(int j=0;j<5;j++){o[j]=k%17;k/=17;if(!o[j])nz=false;}
  if(nz)tab[key]=1+256*feasible(0,o,used);
 }
 long long strict[36][5]={}, relaxed[36][5]={};
 for(int x=0;x<80;x++)if(first[x])for(int y=0;y<80;y++)for(int z=0;z<80;z++){
  const uint8_t* v[15];
  for(int k=0;k<15;k++){
   int j=k<3?k:(k<9?3:4);
   int pos=(ct[0][x][j]*T+ct[1][y][j])*T+ct[2][z][j];
   v[k]=tables.data()+k*stride+pos*80;
  }
  int base[80],other[6][80];
  for(int w=0;w<80;w++){
   base[w]=v[0][w]+17*v[1][w]+289*v[2][w];
   for(int b=0;b<6;b++)other[b][w]=P4*v[9+b][w];
  }
  int h=(x>=10)+(y>=10)+(z>=10);
  for(int a=0;a<6;a++){
   int left[80];
   for(int w=0;w<80;w++)left[w]=base[w]+P3*v[3+a][w];
   for(int b=0;b<6;b++){
    unsigned l=0,r=0;
    for(int w=0;w<10;w++)l+=tab[left[w]+other[b][w]];
    for(int w=10;w<80;w++)r+=tab[left[w]+other[b][w]];
    int s=6*a+b;
    strict[s][h]+=2*(l>>8);strict[s][h+1]+=2*(r>>8);
    relaxed[s][h]+=2*(l&255);relaxed[s][h+1]+=2*(r&255);
   }
  }
 }
 for(int s=0;s<36;s++){
  for(int h=0;h<5;h++)printf("%lld ",strict[s][h]);
  for(int h=0;h<5;h++)printf("%lld ",relaxed[s][h]);
  puts("");
 }
}
'''
with tempfile.TemporaryDirectory(prefix="pentjoin-") as tmp:
    f=Path(tmp)/"join.cpp"; exe=Path(tmp)/"join"; inp=Path(tmp)/"data"
    f.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(f),"-o",str(exe)],check=True)
    with inp.open("wb") as w:
        w.write(ct.tobytes()); w.write(first.tobytes())
        for j,s in spec:
            tr=np.array([16 if val==16 else sum(1<<i for i in range(4) if val&(1<<s[i])) for val in range(17)],np.uint8)
            w.write(tr[np.take(lut.transpose(s),ct[3,:,j],axis=3)].tobytes())
    with inp.open("rb") as r:
        out=subprocess.run([str(exe),str(T)],stdin=r,stdout=subprocess.PIPE,check=True).stdout
M=np.array([list(map(int,l.split())) for l in out.splitlines()],dtype=np.int64)
assert M.shape==(36,10)
assert (M[:,0].min(),M[:,0].max(),16*M[:,0].sum())==(8436,8518,4872192)
counts=M[:,:5].sum(axis=1)
lost=M[:,5:].sum(axis=1)-counts
idx=int(counts.argmin()); a,b=divmod(idx,6); sig=fixed+[reps[a],reps[b]]
print("fully unrestricted strict min/max/sum, frequency at minimum",
      counts.min(),counts.max(),16*counts.sum(),16*sum(counts==counts.min()))
print("minimizing sigmas",sig,"survivors by number of B-bearing pentagons",M[idx,:5].tolist())
print("sum over all wirings by B-bearing pentagon count",(16*M[:,:5].sum(axis=0)).tolist())
print("ignoring ONLY cap-B pairs across a pentagon edge: additional projected tuples min/max",lost.min(),lost.max())
G=nx.Graph()
for i,d in enumerate(steps):
    G.add_edges_from((5*i+u,5*i+v) for u,v in pent(d).edges)
for j,s in enumerate(sig):
    h=20+14*j
    G.add_edges_from((h+u,h+v) for u,v in C.edges)
    G.add_edges_from((5*i+j,h+CP[s[i]]) for i in range(4))
assert len(G)==90 and nx.is_connected(G) and all(d==3 for _,d in G.degree())
D=dict(nx.all_pairs_shortest_path_length(G))
cnf=[]; lit=lambda u,c:1+4*u+c
for u in range(len(G)):
    cnf.append([lit(u,c) for c in range(4)])
    cnf.extend([-lit(u,c),-lit(u,d)] for c,d in it.combinations(range(4),2))
    for v in range(u):
        cnf.extend([-lit(u,c),-lit(v,c)] for c,r in enumerate(R) if D[u][v]<=r)
with Solver(name="g4",bootstrap_with=cnf) as s:
    assert s.solve()
    pos=set(s.get_model())
x=[next(c for c in range(4) if lit(u,c) in pos) for u in range(len(G))]
mins=[min(D[u][v] for u,v in it.combinations(range(len(G)),2) if x[u]==x[v]==c) for c in range(4)]
assert all(d>r for d,r in zip(mins,R))
print("intact minimum witness (4 pentagons; 5 caps)",[''.join(map(str,x[5*i:5*i+5])) for i in range(4)],
      [''.join(map(str,x[20+14*j:34+14*j])) for j in range(5)],"class minima",mins)
```
