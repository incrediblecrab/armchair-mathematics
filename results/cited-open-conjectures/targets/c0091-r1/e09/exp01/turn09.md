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
wire=np.array([tri[:,p]@wt for p in I.permutations(range(3))])
ow=orb[wire[:,rep]]
choice=np.array(list(I.product(range(2),repeat=6)),bool)
pw=12**np.arange(4,-1,-1,dtype=np.int32)

def four(g,ports):
    N=dict(g.adjacency()); triples=[set(a) for a in N.values() if len(a)==3]
    o=[]; used=set(); before=[]; test=[]
    while len(o)<len(g):
        v=max(set(g)-used,key=lambda v:(
            sum(v in a and a-{v}<=used for a in triples),len(used.intersection(N[v])),
            sum(len(a&used) for a in triples if v in a),len(N[v]),-v))
        before.append(tuple(used.intersection(N[v]))); used.add(v);o.append(v)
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
    tab=tab.reshape((12,)*5); z=np.empty((12,)*6,bool)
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

Bs=set(); records={}; cuts=0
for name,g,matching in [('H',h,spokes),('TS',s,joins)]:
    for cut in I.combinations(matching,3):
        q=g.copy();q.remove_edges_from(cut)
        if not nx.is_connected(q):continue
        cuts+=1
        z=four(q,tuple(a for a,b in cut)+tuple(b for a,b in cut))
        for l in I.combinations(range(6),3):
            r=tuple(a for a in range(6) if a not in l)
            A=z.transpose(l+r).reshape(1728,1728)[flip]
            T=A[rep][:,target].sum(axis=2,dtype=np.uint8)
            # Choose independent wire orders canonically, breaking every
            # density tie by the full labelled transition relation.
            variants=[(T[np.ix_(ow[p],ow[b])].tobytes(),p,b) for p,b in I.product(range(6),repeat=2)]
            first=min(variants)[0]
            key,p,b=min((np.packbits(A[np.ix_(wire[p,rep],wire[b])],axis=1,bitorder="little").tobytes(),p,b)
                        for u,p,b in variants if u==first)
            if key in records:continue
            U=A[np.ix_(wire[p],wire[b])]
            B=np.zeros((1728,n,4),np.uint8)
            B[:,:,:3]=np.packbits(U[:,target],axis=2,bitorder="little")
            records[key]=(B,(name,cut,l,r,p,b))
            Bs.update(images(T>0))
bm=mins(Bs);todo=set(bm);canon=[]
while todo:
    k=next(iter(todo));imgs=images(matrix(k));canon.append(min(imgs));todo.difference_update(imgs)
right=[matrix(k)[p] for k in sorted(canon) for p in ow]
live={k:matrix(k) for k in canon}; queue=deque(sorted(live));cnt=0
while queue:
    k=queue.popleft()
    if k not in live:continue
    u=live[k]
    for v in right:
        w=(u@v)>0;j=integer(w);cnt+=1
        if any(j&y==y for y in bm):continue
        imgs=set(images(w));key=min(imgs)
        bm=[y for y in bm if not any(y&x==x for x in imgs)]+list(imgs)
        for old in list(live):
            if any(old&x==x for x in imgs):del live[old]
        live[key]=matrix(key);queue.append(key)
print("cuts, ordered letters, actual relations modulo independent wire orders, residual minima",
      cuts,720*cuts,len(records),len(bm),"setup seconds",round(time.monotonic()-t0,2),flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cassert>
using namespace std;
constexpr int N=74, S=1728;
struct Bits{uint64_t x=0,y=0;
 void put(int c){if(c<64)x|=1ull<<c;else y|=1ull<<(c-64);}
 bool meet(Bits b)const{return (x&b.x)||(y&b.y);}
 int size()const{return __builtin_popcountll(x)+__builtin_popcountll(y);}
};
struct alignas(64) Row{uint32_t m[80]{};};
using Rows=array<Bits,N>;
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb"); assert(f);
 int32_t h[2];assert(fread(h,4,2,f)==2);
 int K=h[0],M=h[1]; vector<uint16_t> ws(6*S),dc(6*N);
 vector<uint8_t> res(M*N*N);
 assert(fread(ws.data(),2,ws.size(),f)==ws.size());
 assert(fread(dc.data(),2,dc.size(),f)==dc.size());
 assert(fread(res.data(),1,res.size(),f)==res.size());
 vector<array<vector<int>,N>> L(K);vector<Row> R(K*S);
 for(int i=0;i<K;i++){
    for(int a=0;a<N;a++){uint8_t buf[S/8];assert(fread(buf,1,S/8,f)==S/8);
      for(int s=0;s<S;s++)if((buf[s/8]>>(s%8))&1)L[i][a].push_back(s);}
    for(int s=0;s<S;s++)assert(fread(R[i*S+s].m,4,N,f)==N);
 }
 assert(fgetc(f)==EOF);fclose(f);
 vector<Rows> masks(M);
 for(int j=0;j<M;j++)for(int a=0;a<N;a++)for(int c=0;c<N;c++)
   if(res[(j*N+a)*N+c])masks[j][a].put(c);
 long long cases=0,pairfails=0,uncovered=0,missing=0;
 int smallest=N*N,mind=N; array<int,4> first{},firstd{};
 for(int j=0;j<K;j++)for(int p=0;p<6;p++){
   vector<Row> tile(S);
   for(int s=0;s<S;s++)tile[s]=R[j*S+ws[p*S+s]];
   for(int i=0;i<K;i++){
     Rows F{};int cells=0,diag[6]={};
     for(int a=0;a<N;a++){
       Row out;
       for(int s:L[i][a]){
         auto& b=tile[s];
         for(int c=0;c<80;c++)out.m[c]|=b.m[c];
       }
       for(int c=0;c<N;c++)if(out.m[c]==0xffffff)F[a].put(c);
       for(int u=0;u<6;u++){int t=dc[u*N+a];diag[u]+=(out.m[t/24]>>(t%24))&1;}
       cells+=F[a].size();
     }
     smallest=min(smallest,cells);cases++;
     for(int u=0;u<6;u++){mind=min(mind,diag[u]);
       if(!diag[u]&&++pairfails==1)firstd={i,j,p,u};}
     bool bad=false;
     for(int m=0;m<M;m++){
       bool ok=false;
       for(int a=0;a<N&&!ok;a++)ok=F[a].meet(masks[m][a]);
       if(!ok){bad=true;if(++missing==1)first={i,j,p,m};}
     }
     uncovered+=bad;
   }
 }
 printf("exact pair products %lld, distinguished closure wirings %lld, empty diagonals %lld, minimum diagonal orbits %d\n",
 cases,6*cases,pairfails,mind);
 printf("minimum full orbit rectangles %d; residual comparisons %lld, missing %lld on %lld pair products\n",
 smallest,M*cases,missing,uncovered);
 if(pairfails)printf("first empty exact pair %d %d %d %d\n",firstd[0],firstd[1],firstd[2],firstd[3]);
 if(missing)printf("first unmatched residual %d %d %d %d\n",first[0],first[1],first[2],first[3]);
}
'''
s0=wire[:,rep]
dc=24*orb[s0]+(target[orb[s0]]==s0[:,:,None]).argmax(axis=2)
res=np.array([matrix(k).T for k in sorted(bm)],dtype=np.uint8)
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp);(path/"check.cpp").write_text(cpp)
    with (path/"data").open("wb") as f:
        f.write(np.array([len(records),len(res)],np.int32).tobytes())
        f.write(wire.astype(np.uint16).tobytes());f.write(dc.astype(np.uint16).tobytes())
        f.write(res.tobytes())
        for key,(B,desc) in records.items():f.write(key);f.write(B.tobytes())
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(path/"check.cpp"),"-o",str(path/"check")],check=True)
    subprocess.run([str(path/"check"),str(path/"data")],check=True)
print("elapsed",round(time.monotonic()-t0,2))
```
