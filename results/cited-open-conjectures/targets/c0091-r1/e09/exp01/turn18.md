```python
import itertools as I, time, tempfile, subprocess
from pathlib import Path
import numpy as np
import networkx as nx

start=time.monotonic()
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
tri=np.array(list(I.product(range(12),repeat=3)),np.int32)
wt=np.array([144,12,1]);act=D[:,tri]@wt
rep=np.unique(act.min(axis=0));assert len(rep)==74
orb=np.searchsorted(rep,act.min(axis=0));canon=(act==rep[orb]).argmax(axis=0)
W=list(I.permutations(range(3)));wire=np.array([tri[:,p]@wt for p in W])
flip=np.array([E.index((b,a)) for a,b in E])[tri]@wt
H=nx.Graph([(0,1)])
for a,b,v in [(0,2,4),(0,3,5),(1,2,6),(1,3,7),(2,3,8)]:nx.add_path(H,[a,v,b])
nx.add_cycle(H,range(9,14));H.add_edges_from((v,v+5) for v in range(4,9))
blocks=((0,1,4,5),(2,3,6,8),(7,9,10,11,12,13))
seams=[[(1,6),(4,2),(5,3)],[(3,7),(6,11),(8,13)],[(7,1),(9,4),(10,5)]]

def table(vertices,L,R):
    g=H.subgraph(vertices)
    ports=L+R;idx={v:[i for i in range(6) if ports[i]==v] for v in g}
    z=np.zeros((12,)*6,bool);c={}
    def f(i,k):
        if i<len(vertices):
            v=vertices[i]
            for a in range(min(k+1,4)):
                if any(c.get(w)==a for w in g[v]):continue
                c[v]=a;f(i+1,max(k,a+1));del c[v]
            return
        opts=[];order=[]
        for v in g:
            base={c[w] for w in g[v]};ii=idx[v]
            op=[tuple(E.index((c[v],b)) for b in t)
                for t in I.product(set(range(4))-{c[v]},repeat=len(ii)) if len(base.union(t))==2]
            if not op:return
            opts.append(op);order.extend(ii)
        rows=np.array([sum(q,()) for q in I.product(*opts)],np.int32)[:,np.argsort(order)]
        z[tuple(D[:,rows].transpose(2,0,1))]=1
    f(0,0)
    return z.reshape(1728,1728)[flip]

letters={}; anchor=[]
for i,S in enumerate(blocks):
    L=tuple(v for _,v in seams[i-1]);R=tuple(v for v,_ in seams[i])
    for direction,(l,r) in enumerate([(L,R),(R,L)]):
        A=table(S,l,r)
        for t in range(6):
            U=A[:,wire[t]]
            key=np.packbits(U[rep],axis=1,bitorder="little").tobytes()
            if key not in letters:
                letters[key]=(len(letters),(i,direction,t),np.packbits(U,axis=1,bitorder="little").tobytes())
            if direction==t==0:anchor.append(letters[key][0])
K=len(letters)
print("actual distinct four-letters",K,"anchor",anchor,flush=True)

# Work with ALL products, regardless of unrestricted feasibility. A lower
# basis for words of length >=2 is sufficient: if every pair of basis
# elements closes, all words of length >=4 close on the labelled palette.
# At every depth, earlier surviving products can dominate an extension.
# Seed first with the actual two-letter products (not with the letters).
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
constexpr int N=74,S=1728,B=27,Q=N*B;
using M=array<uint64_t,Q>;
using Clock=chrono::steady_clock;
struct T{M m;int size;vector<int> w;};
int size(const M&a){int v=0;for(auto u:a)v+=__builtin_popcountll(u);return v;}
bool sub(const M&a,const M&b){for(int i=0;i<Q;i++)if(a[i]&~b[i])return false;return true;}
M mul(const M&x,const uint64_t*f){
 M y{};
 for(int a=0;a<N;a++){auto*out=&y[a*B];
   for(int g=0;g<B;g++){auto v=x[a*B+g];while(v){
     int s=64*g+__builtin_ctzll(v);v&=v-1;auto*z=f+s*B;
     for(int b=0;b<B;b++)out[b]|=z[b];
   }}
 }
 return y;
}
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");assert(f);int k;assert(fread(&k,4,1,f)==1);
 vector<int> transpose(N*S);assert(fread(transpose.data(),4,N*S,f)==N*S);
 vector<M>L(k);vector<uint64_t>F(size_t(k)*S*B);
 for(int j=0;j<k;j++){assert(fread(L[j].data(),8,Q,f)==Q);
   assert(fread(&F[size_t(j)*S*B],8,S*B,f)==S*B);}
 fclose(f);
 vector<T>basis;vector<int>front;vector<char>live;
 auto insert=[&](M&x,const vector<int>&w,vector<int>&next){
   int v=size(x);
   for(int h=0;h<(int)basis.size();h++)
     if(live[h]&&basis[h].size<=v&&sub(basis[h].m,x))return false;
   for(int h=0;h<(int)basis.size();h++)
     if(live[h]&&v<=basis[h].size&&sub(x,basis[h].m))live[h]=0;
   next.push_back(basis.size());basis.push_back({x,v,w});live.push_back(1);return true;
 };
 for(int i=0;i<k;i++)for(int j=0;j<k;j++){M x=mul(L[i],&F[size_t(j)*S*B]);insert(x,{i,j},front);}
 int pairs=count(live.begin(),live.end(),1);printf("length 2 minima %d\n",pairs);fflush(stdout);
 auto t0=Clock::now();bool complete=true;int depth=2;
 auto seconds=[&](){return chrono::duration<double>(Clock::now()-t0).count();};
 while(!front.empty()&&depth<12&&complete){
   vector<int>next;long long tests=0;depth++;
   for(int u:front){
     if(!live[u])continue;
     // Keep a copy across vector reallocations.
     M base=basis[u].m;vector<int>w=basis[u].w;w.push_back(0);
     for(int j=0;j<k;j++){
       w.back()=j;M x=mul(base,&F[size_t(j)*S*B]);insert(x,w,next);tests++;
     }
     if(seconds()>155||basis.size()>12500){complete=false;break;}
   }
   printf("depth %d expanded %lld inserted %zu live %ld elapsed %.1f\n",
      depth,tests,next.size(),long(count(live.begin(),live.end(),1)),seconds());fflush(stdout);
   front=move(next);
 }
 complete=complete&&front.empty();
 vector<int>ids;
 for(int i=0;i<(int)basis.size();i++)if(live[i])ids.push_back(i);
 long long bad=0,comparisons=0;bool all=true;
 for(int h:ids){
   M y{};
   for(int v=0;v<N*S;v++){
     int p=transpose[v];
     if((basis[h].m[p/64]>>(p%64))&1)y[v/64]|=1ull<<(v%64);
   }
   for(int j:ids){
     bool pass=false;
     for(int b=0;b<Q;b++)if(y[b]&basis[j].m[b]){pass=true;break;}
     comparisons++;
     if(!pass){
       if(!bad){printf("first empty exact concatenation:");for(int a:basis[j].w)printf(" %d",a);
         printf(" |");for(int a:basis[h].w)printf(" %d",a);puts("");}
       bad++;
     }
   }
   if(seconds()>225){all=false;break;}
 }
 printf("fixed point %d; minimum basis products %zu; labelled concatenations %lld; complete pair check %d; empty %lld\n",
    int(complete),ids.size(),comparisons,int(all),bad);
}
'''
# At row root r and output s, the transposed relation asks (s,r).
# Apply the SAME palette permutation to both to put s in canonical form.
tr=(orb[None,:]*1728+act[canon[None,:],rep[:,None]]).astype(np.int32)
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp);(path/"check.cpp").write_text(cpp)
    with (path/"data").open("wb") as f:
        f.write(np.array([K],np.int32).tobytes());f.write(tr.tobytes())
        for key,(j,desc,full) in letters.items():f.write(key);f.write(full)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(path/"check.cpp"),"-o",str(path/"check")],check=True)
    subprocess.run([str(path/"check"),str(path/"data")],check=True)
print("letter recipes",[(j,desc) for j,desc,_ in letters.values()])
print("seconds",round(time.monotonic()-start,2))
```
