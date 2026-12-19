```python
import itertools as I, time, subprocess, tempfile
from pathlib import Path
from collections import deque
import numpy as np
import networkx as nx

t0=time.monotonic()
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
rev=np.array([E.index((b,a)) for a,b in E])
norm=np.array([next(d for d in D if d[i]==0) for i in range(12)])
sw=D[P.index((0,1,3,2))]
tri=np.array(list(I.product(range(12),repeat=3)),np.int32)
wt=np.array([144,12,1]); act=D[:,tri]@wt
rep=np.unique(act.min(axis=0)); n=len(rep); assert n==74
orb=np.searchsorted(rep,act.min(axis=0)); target=act[:,rep].T
flip=rev[tri]@wt
ow=np.array([orb[tri[rep][:,p]@wt] for p in I.permutations(range(3))])
choice=np.array(list(I.product(range(2),repeat=6)),bool)
pw=12**np.arange(4,-1,-1,dtype=np.int32)

def four(g,ports):
    N=dict(g.adjacency()); triples=[set(a) for a in N.values() if len(a)==3]
    o=[]; used=set(); before=[]; test=[]
    while len(o)<len(g):
        v=max(set(g)-used,key=lambda v:(
            sum(v in a and a-{v}<=used for a in triples),len(used.intersection(N[v])),
            sum(len(a&used) for a in triples if v in a),len(N[v]),-v))
        before.append(tuple(used.intersection(N[v])));used.add(v);o.append(v)
        test.append([tuple(a-{v}) for a in triples if v in a and a<=used])
    c={};sig=set()
    def dfs(i,k):
        if i==len(g):
            row=[]
            for v in ports:
                a,b=(c[j] for j in N[v])
                lo,hi=sorted((a,b) if a!=b else set(range(4))-{a,c[v]})
                row.append(12*E.index((c[v],lo))+E.index((c[v],hi)))
            sig.add(tuple(row));return
        v=o[i]
        for x in range(min(4,k+1)):
            if any(c[j]==x for j in before[i]) or any(len({c[a],c[b],x})!=2 for a,b in test[i]):continue
            c[v]=x;dfs(i+1,max(k,x+1))
    dfs(0,0)
    tab=np.zeros(12**5,bool); ss=list(sig)
    for i in range(0,len(ss),256):
        s=np.array(ss[i:i+256],np.int32)
        d=np.where(choice[None,:,:],(s%12)[:,None,:],(s//12)[:,None,:])
        u=norm[d[:,:,0,None],d][:,:,1:]
        tab[u@pw]=1;tab[sw[u]@pw]=1
    tab=tab.reshape((12,)*5);z=np.empty((12,)*6,bool)
    for i,p in enumerate(norm):z[i]=tab[np.ix_(p,p,p,p,p)]
    return z
def integer(x):return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def matrix(k):
    return np.unpackbits(np.frombuffer(k.to_bytes((n*n+7)//8,"little"),np.uint8),
                         bitorder="little")[:n*n].reshape(n,n)
def images(m):return [integer(m[np.ix_(a,b)]) for a in ow for b in ow]
def mins(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any(x&y==y for y in ans):ans.append(x)
    return ans
h=nx.Graph([(0,1)])
for a,b,c in [(0,2,4),(0,3,5),(1,2,6),(1,3,7),(2,3,8)]:nx.add_path(h,[a,c,b])
nx.add_cycle(h,range(9,14))
spokes=[(v,v+5) for v in range(4,9)];h.add_edges_from(spokes)
s=nx.Graph()
for cy in [(0,1,2),(5,8,9),(3,6,4,7)]:nx.add_cycle(s,cy)
joins=[(0,3),(1,4),(2,5),(6,8),(7,9)];s.add_edges_from(joins)

Bs=set(); profiles={}; cuts=0
for name,g,matching in [('H',h,spokes),('TS',s,joins)]:
    for cut in I.combinations(matching,3):
        q=g.copy();q.remove_edges_from(cut)
        if not nx.is_connected(q):continue
        cuts+=1
        z=four(q,tuple(a for a,b in cut)+tuple(b for a,b in cut))
        for l in I.combinations(range(6),3):
            r=tuple(a for a in range(6) if a not in l)
            A=z.transpose(l+r).reshape(1728,1728)[flip[rep]]
            T=A[:,target].sum(axis=2,dtype=np.uint8)
            # Independent exterior wire permutations will be accounted for
            # by the residual language; only a middle permutation stays free.
            k=min(T[np.ix_(a,b)].tobytes() for a in ow for b in ow)
            if k not in profiles:
                u=np.frombuffer(k,np.uint8).reshape(n,n)
                profiles[k]=u;Bs.update(images(u>0))
Ts=np.array(list(profiles.values()))
bm=mins(Bs);todo=set(bm);canon=[]
while todo:
    k=next(iter(todo));imgs=images(matrix(k));canon.append(min(imgs));todo.difference_update(imgs)
right=[matrix(k)[p] for k in sorted(canon) for p in ow]
live={k:matrix(k) for k in canon}; queue=deque(sorted(live));cnt=0
while queue:
    k=queue.popleft()
    if k not in live:continue
    for v in right:
        w=(live[k]@v)>0 if k in live else (matrix(k)@v)>0
        j=integer(w);cnt+=1
        if any(j&y==y for y in bm):continue
        imgs=set(images(w));key=min(imgs)
        bm=[y for y in bm if not any(y&x==x for x in imgs)]+list(imgs)
        for old in list(live):
            if any(old&x==x for x in imgs):del live[old]
        live[key]=matrix(key);queue.append(key)
print("cuts, ordered letters, density profiles modulo wiring, orbit minima, extensions",
      cuts,720*cuts,len(Ts),len(bm),cnt,flush=True)

# For fixed endpoints in orbits a,c, a middle orbit b has 24 palette
# permutations. At least T_A[a,b]+T_B[b,c]-24 of them join both tiles.
# A positive bound puts the ENTIRE labelled a-by-c rectangle in the product.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cassert>
using namespace std;
constexpr int N=74;
struct Bits{uint64_t x=0,y=0;
 void put(int c){if(c<64)x|=1ull<<c;else y|=1ull<<(c-64);}
 void add(Bits b){x|=b.x;y|=b.y;}
 bool meet(Bits b)const{return (x&b.x)||(y&b.y);}
 int size()const{return __builtin_popcountll(x)+__builtin_popcountll(y);}
};
using Rows=array<Bits,N>;
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb"); assert(f);
 int32_t h[3];assert(fread(h,4,3,f)==3);
 int K=h[0],M=h[1],Z=h[2];
 vector<unsigned char> T(K*N*N),ws(6*N),res(M*N*N);
 assert(fread(T.data(),1,T.size(),f)==T.size());
 assert(fread(ws.data(),1,ws.size(),f)==ws.size());
 assert(fread(res.data(),1,res.size(),f)==res.size());fclose(f);
 vector<Rows> masks(M);
 for(int j=0;j<M;j++)for(int a=0;a<N;a++)for(int c=0;c<N;c++)
   if(res[(j*N+a)*N+c])masks[j][a].put(c);
 long long cases=0,uncovered[2]={},missing[2]={};
 int smallest=N*N;array<int,4> first[2];
 for(int j=0;j<K;j++)for(int p=0;p<6;p++){
   Bits lookup[N][25]{};
   for(int b=0;b<N;b++)for(int c=0;c<N;c++){
     int d=T[(j*N+ws[p*N+b])*N+c];
     for(int t=25-d;t<=24;t++)lookup[b][t].put(c);
   }
   for(int i=0;i<K;i++){
     Rows F{};int cells=0;
     for(int a=0;a<N;a++){
       const unsigned char*u=&T[(i*N+a)*N];
       for(int b=0;b<N;b++) F[a].add(lookup[b][u[b]]);
       cells+=F[a].size();
     }
     smallest=min(smallest,cells);cases++;
     bool bad[2]={};
     for(int m=0;m<M;m++){
       bool ok=false;
       for(int a=0;a<N&&!ok;a++)ok=F[a].meet(masks[m][a]);
       if(!ok){int v=(m>=Z);missing[v]++;bad[v]=true;
         if(missing[v]==1)first[v]={i,j,p,m};}
     }
     for(int v=0;v<2;v++)uncovered[v]+=bad[v];
   }
 }
 printf("density pair cases %lld; minimum guaranteed full rectangles %d\n",cases,smallest);
 for(int v=0;v<2;v++){
   printf("%s: uncertified pair cases %lld, missing residual tests %lld",
    v?"length >=3":"length 2",uncovered[v],missing[v]);
   if(missing[v])printf(", first (i,j,p,residual) %d %d %d %d",
    first[v][0],first[v][1],first[v][2],first[v][3]);
   puts("");
 }
}
'''
empty=[np.eye(n,dtype=np.uint8)[p] for p in ow]
res=np.array(empty+[matrix(k).T for k in sorted(bm)],dtype=np.uint8)
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp);(path/"check.cpp").write_text(cpp)
    (path/"data").write_bytes(np.array([len(Ts),len(res),len(empty)],np.int32).tobytes()
        +Ts.tobytes()+ow.astype(np.uint8).tobytes()+res.tobytes())
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(path/"check.cpp"),"-o",str(path/"check")],check=True)
    subprocess.run([str(path/"check"),str(path/"data")],check=True)
print("elapsed",round(time.monotonic()-t0,2))
```
