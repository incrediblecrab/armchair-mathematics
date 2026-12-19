```python
# Use one deterministic coverage certificate for all five flags, including
# (5,6,7), without SAT. Count every boundary used as a multiplicity
# certificate exactly, rather than stopping the LR recursion at four.
import hashlib, itertools, subprocess, tempfile, time
from collections import defaultdict
from pathlib import Path
import numpy as np

def small_lr(L,M,N):
    if any(x>y for x,y in zip(L,N)): return 0
    cells=[(i,j) for i in range(len(L)) for j in range(N[i]-1,L[i]-1,-1)]
    G=[[0]*v for v in N]; u=[0]*len(L)
    def dfs(t,cap):
        if t==len(cells): return 1
        i,j=cells[t]; s=0
        for v in range(1+(G[i-1][j] if i else 0),(G[i][j+1] if j+1<N[i] else i+1)+1):
            k=v-1
            if u[k]==M[k] or (k and u[k]==u[k-1]): continue
            G[i][j]=v;u[k]+=1;s+=dfs(t+1,cap-s);u[k]-=1;G[i][j]=0
            if s==cap: break
        return s
    return dfs(0,2)

H=[]
for n in range(1,8):
    S=list(itertools.combinations(range(8),n))
    tau={s:tuple(reversed([u-i for i,u in enumerate(s)])) for s in S}
    groups=defaultdict(list)
    for s in S:groups[sum(tau[s])].append(s)
    for i in S:
        for j in S:
            for k in groups[sum(tau[i])+sum(tau[j])]:
                if small_lr(tau[i],tau[j],tau[k])==1:
                    h=[0]*24
                    for a in i:h[a]=1
                    for a in j:h[a+8]=1
                    for a in k:h[a+16]=-1
                    H.append(h)
H=np.asarray(H,dtype=np.int32);assert H.shape==(8499,24)
gap=(2,3,4,5,6,10,11,12,13,14,17,18,19,20,21,22)
def costok(mask):
    gg=[0]*24
    for i,j in enumerate(gap):gg[j]=(mask>>i)&1
    cc=[]
    for o in (0,8,16):
        c=0;b=1
        for g in gg[o:o+7]:
            if g:b=1
            else:c+=b;b+=1
        cc.append(c)
    return max(cc)<=9 and sum(cc)<=13
ok=[costok(i) for i in range(65536)]
C=[65535^s for s in range(65536) if not ok[s] and
   all(ok[s|(1<<i)] for i in range(16) if not (s>>i)&1)]
assert len(C)==1839

def generators(f):
    p,q,r=f
    slots=[(i,j) for i in range(3,9) for j in range(3,min(i,7)+1)]
    ix={s:k for k,s in enumerate(slots,6)};n=6+len(slots)
    def array(x):
        m=sum(x[ix[t,3]] for t in range(3,9))
        a=[[0]*9 for _ in range(9)]
        a[1][1]=a[2][2]=m-x[0];a[p][1]=a[q][2]=x[0]
        for (i,j),k in ix.items():a[i][j]=x[k]
        return a
    def lift(x):
        a=array(x);fixed=[a[r][3]-x[0],a[1][1]]
        for j in range(4,8):
            for i in range(j,9):
                fixed.append(sum(a[t][j-1] for t in range(1,i))-sum(a[t][j] for t in range(1,i+1)))
        skew=[x[i-3]+sum(a[i-1][1:j])-sum(a[i][1:j+1])
              for i in range(4,9) for j in range(1,i+1)]
        return tuple(x+fixed+skew),n+len(fixed)
    G=[]
    for i in range(1,6):
        x=[0]*n;x[i]=1;G.append(lift(x)[0])
    for size in range(3,8):
        for t in itertools.combinations(range(1,9),size):
            h=int(t[:3]==f)
            if not h and not(t[:2]==(1,2) and t[2]<=r):continue
            x=[0]*n;x[0]=h
            for j in range(3,size+1):x[ix[t[j-1],j]]+=1
            v,first=lift(x);G.append(v)
    for k in range(first,len(G[0])):
        if min(g[k] for g in G)>=0:continue
        queue=defaultdict(set)
        for g in G:queue[sum(g[:n])].add(g)
        sides={-1:[],0:[],1:[]}
        while queue:
            for g in sorted(queue.pop(min(queue))):
                s=(g[k]>0)-(g[k]<0)
                def dominates(t):
                    return s*t[k]<=s*g[k] and all(a<=b for a,b in zip(t[:k],g[:k]))
                if any(map(dominates,sides[0])) or (s and any(map(dominates,sides[s]))):continue
                if s:
                    for t in sides[-s]:
                        if g[0]+t[0]<=1:
                            u=tuple(a+b for a,b in zip(g,t))
                            queue[sum(u[:n])].add(u)
                sides[s].append(g)
        G=sides[0]+sides[1]
    U=[set(),set()]
    for x in G:
        assert min(x)>=0
        a=array(x);L=[0]*8
        for i in range(6,1,-1):L[i]=L[i+1]+x[i-1]
        L[0]=L[1]=L[2]
        M=[sum(a[t][j] for t in range(j,9)) for j in range(1,9)]
        N=[l+sum(row) for l,row in zip(L,a[1:])]
        U[x[0]].add(tuple(L+M+N))
    return list(map(sorted,U))

def encode(Z,E):
    V=Z+E;W=H@np.asarray(V,dtype=np.int32).T
    assert W.min()>=0
    supp=[sum((b[j]>b[j+1])<<i for i,j in enumerate(gap)) for b in V]
    hit=np.vstack((W>0,[[bool(s&c) for s in supp] for c in C]))
    bz=np.packbits(hit[:,:len(Z)],axis=1,bitorder="little")
    masks=[int.from_bytes(row.tobytes(),"little") for row in bz]
    lines=[f"{len(Z)} {len(E)}"]+[" ".join(map(str,b)) for b in V]
    for j in range(len(E)):
        req={masks[i] for i in np.flatnonzero(~hit[:,len(Z)+j])}
        minimal=[]
        for m in sorted(req,key=lambda t:(t.bit_count(),t)):
            if not any((o&m)==o for o in minimal):minimal.append(m)
        lines.append(str(len(minimal)))
        for m in minimal:
            lines.append(" ".join(str((m>>(64*i))%2**64) for i in range(3)))
    return ("\n".join(lines)+"\n").encode()

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using B=array<int,24>; using U=uint64_t; using M=array<U,3>;
struct Hash{size_t operator()(const B&b)const{
 U h=1469598103934665603ULL;for(int x:b){h^=x;h*=1099511628211ULL;}return h;
}};
unordered_map<B,U,Hash> memo;
U maxcount=0,audit=1469598103934665603ULL;
void mix(U v){audit^=v;audit*=1099511628211ULL;}
B add(B b,const B&c){for(int i=0;i<24;i++)b[i]+=c[i];return b;}
U coeff(const B&b){
 auto it=memo.find(b);if(it!=memo.end())return it->second;
 int used[8]{}, G[8][128]{};
 vector<pair<int,int>> cells;
 for(int i=0;i<8;i++){
  assert(b[16+i]<128);
  for(int j=b[16+i]-1;j>=b[i];j--)cells.push_back({i,j});
 }
 U n=0;
 auto dfs=[&](auto&&self,int t)->void{
  if(t==(int)cells.size()){assert(n<numeric_limits<U>::max());++n;return;}
  auto [i,j]=cells[t];int lo=1+(i?G[i-1][j]:0),hi=j+1<b[i+16]?G[i][j+1]:i+1;
  for(int v=lo;v<=hi;v++){
   int k=v-1;if(used[k]==b[8+k]||(k&&used[k]==used[k-1]))continue;
   G[i][j]=v;++used[k];self(self,t+1);--used[k];G[i][j]=0;
  }
 };
 dfs(dfs,0);assert(n);memo.emplace(b,n);maxcount=max(maxcount,n);return n;
}
M inter(M a,M b){for(int w=0;w<3;w++)a[w]&=b[w];return a;}
int pop(M m){int s=0;for(auto u:m)s+=__builtin_popcountll(u);return s;}
void bit(M&m,int j){m[j/64]|=U(1)<<(j%64);}
bool has(const M&m,int j){return (m[j/64]>>(j%64))&1;}
vector<B> Z,E;
vector<vector<M>> clauses;
vector<M> compatible;
U nodes=0,impossible=0,full=0,singlecuts=0,paircuts=0,rootfull=0;
unsigned depthmax=0;
void cover(const B&b,const vector<M>&req,M allowed,unsigned depth){
 ++nodes;depthmax=max(depthmax,depth);mix(Hash{}(b));
 M choice{};int best=999;
 for(auto m:req){
  M u=inter(m,allowed);int n=pop(u);
  if(n<best){best=n;choice=u;if(!n)break;}
 }
 if(best==0){++impossible;mix(0);return;}
 U c=coeff(b);mix(c);
 if(c>=4){++full;return;}
 if(req.empty()){
  cout<<"SMALL strict/cost generator "<<c;for(auto x:b)cout<<" "<<x;cout<<endl;exit(17);
 }
 for(int w=0;w<3;w++)for(U u=choice[w];u;u&=u-1){
  int j=64*w+__builtin_ctzll(u);
  allowed[w]&=~(U(1)<<(j%64));
  vector<M> rem;for(auto m:req)if(!has(m,j))rem.push_back(m);
  cover(add(b,Z[j]),rem,inter(allowed,compatible[j]),depth+1);
 }
}
int main(){
 int nz,ne;cin>>nz>>ne;assert(nz<=192);Z.resize(nz);E.resize(ne);clauses.resize(ne);
 for(auto &b:Z)for(auto &x:b)cin>>x;
 for(auto &b:E)for(auto &x:b)cin>>x;
 for(auto &rs:clauses){
  int n;cin>>n;rs.resize(n);for(auto &m:rs)for(auto &u:m)cin>>u;
 }
 assert(cin);
 for(int t=0;t<ne;t++){
  const B&e=E[t];U c=coeff(e);mix(t);mix(c);
  if(c>=4){rootfull++;continue;}
  M allowed{};compatible.assign(nz,M{});
  for(int j=0;j<nz;j++){
   c=coeff(add(e,Z[j]));mix(c);
   if(c<4)bit(allowed,j);else ++singlecuts;
  }
  for(int i=0;i<nz;i++)if(has(allowed,i)){
   B a=add(e,Z[i]);
   for(int j=i+1;j<nz;j++)if(has(allowed,j)){
    c=coeff(add(a,Z[j]));mix(c);
    if(c<4){bit(compatible[i],j);bit(compatible[j],i);}else ++paircuts;
   }
  }
  cover(e,clauses[t],allowed,0);
 }
 cout<<"all roots covered; roots already four="<<rootfull<<" single/pair exclusions="
     <<singlecuts<<"/"<<paircuts<<" nodes="<<nodes<<" empty-clause leaves="<<impossible
     <<" direct coefficient leaves="<<full<<" maximum depth="<<depthmax
     <<" distinct exact coefficients="<<memo.size()<<" largest="<<maxcount
     <<" replay="<<hex<<audit<<dec<<endl;
}
'''
end=time.monotonic()+261
with tempfile.TemporaryDirectory(prefix="lr8_exact_replay_") as tmp:
    path=Path(tmp);(path/"check.cpp").write_text(cpp);exe=str(path/"check")
    subprocess.run(["g++","-O3","-std=c++17",str(path/"check.cpp"),"-o",exe],check=True)
    for f in [(5,6,7),(4,5,6),(4,5,7),(4,5,8),(5,6,8)]:
        start=time.monotonic()
        Z,E=generators(f);data=encode(Z,E)
        print("flag",f,"input certificate SHA256",hashlib.sha256(data).hexdigest(),flush=True)
        if time.monotonic()>=end:break
        try:
            run=subprocess.run([exe],input=data,capture_output=True,timeout=end-time.monotonic())
        except subprocess.TimeoutExpired:
            print("replay timeout",f,flush=True);break
        print(run.stdout.decode(),run.stderr.decode(),"rc",run.returncode,
              "seconds",round(time.monotonic()-start,2),flush=True)
        if run.returncode:break
```
