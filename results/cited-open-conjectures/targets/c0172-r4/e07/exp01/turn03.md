```python
from itertools import chain
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def rotations(F):
    R=[{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F:
        R[a][b]=c; R[b][c]=a; R[c][a]=b
    return R

def key(R,root=None):
    S=[(v,w) for v in (range(len(R)) if root is None else [root]) for w in R[v]]
    m=min((len(R[v]),len(R[w])) for v,w in S)
    S=[(v,w) for v,w in S if (len(R[v]),len(R[w]))==m]
    best=None
    for T in (R,[{j:i for i,j in row.items()} for row in R]):
        for v,w in S:
            q=[(v,w)]; ix={v:0}; rows=[]
            for x,y in q:
                row=[]
                for _ in T[x]:
                    if y not in ix:
                        ix[y]=len(ix); q.append((y,x))
                    row.append(ix[y]); y=T[x][y]
                rows.append(tuple(row))
            z=tuple(rows)
            if best is None or z<best: best=z
    return best

def disks(n):
    F=[(0,1,2),(0,3,1),(1,3,2),(2,3,0)]
    for v in range(4,n+1):
        a,b,c=F.pop(); F.extend([(a,b,v),(b,c,v),(c,a,v)])
    todo=[F]; seen={key(rotations(F))}
    for F in todo:
        R=rotations(F); roots=set()
        for v,row in enumerate(R):
            if len(row)!=4: continue
            k=key(R,v)
            if k in roots: continue
            roots.add(k); b=min(row); rim=[]
            for i in range(4): rim.append(b); b=row[b]
            vs=rim+[x for x in range(n+1) if x!=v and x not in rim]
            yield sorted(tuple(sorted(vs.index(x) for x in f)) for f in F if v not in f)
        E={(f[i],f[(i+1)%3]):(t,f[(i+2)%3]) for t,f in enumerate(F) for i in range(3)}
        for (a,b),(t,c) in E.items():
            if a>=b: continue
            u,d=E[b,a]
            if (c,d) in E: continue
            G=F.copy(); G[t],G[u]=(c,d,b),(d,c,a)
            k=key(rotations(G))
            if k not in seen: seen.add(k); todo.append(G)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
using namespace std;
using W=uint64_t;
using M=uint16_t;
using F=array<int,3>;
int pc(int i){return __builtin_popcount(i);}
struct P{
 int meta=0;
 array<vector<M>,15> a;
 void add(int i,M t){
  auto& v=a[i];
  for(M u:v)if((t&u)==t)return;
  v.erase(remove_if(v.begin(),v.end(),[t](M u){return (t&u)==u;}),v.end());v.push_back(t);
 }
};
int H[15],ix[256],nh;
void init(){
 for(int h=0;h<256;h++){
  int x=-1;bool ok=1;
  for(int j=0;j<4;j++){int c=h>>(2*j)&3;if(c>x+1)ok=0;x=max(x,c);}
  if(ok){ix[h]=nh;H[nh++]=h;}
 }assert(nh==15);
}
P orient(const P&p,int d){
 P q;int at[4];
 for(int i=0;i<4;i++){at[i]=(d/2+(d%2?4-i:i))%4;q.meta|=(p.meta>>at[i]&1)<<i;}
 for(int i=0;i<2;i++)q.meta|=(p.meta>>(4+(at[i]%2))&1)<<(4+i);
 for(int j=0;j<15;j++){
  int col[4]={-1,-1,-1,-1},next=0,h=0,L[16]={};
  for(int i=0;i<4;i++){int c=H[j]>>(2*at[i])&3;if(col[c]<0)col[c]=next++;h|=col[c]<<(2*i);}
  for(auto&c:col)if(c<0)c=next++;
  for(int x=0;x<16;x++)for(int k=0;k<4;k++)if(x>>k&1)L[x]|=1<<col[k];
  for(M t:p.a[j]){
   int s=0;for(int i=0;i<4;i++)s|=L[(t>>(4*at[i]))&15]<<(4*i);
   q.a[ix[h]].push_back(s);
  }
 }
 return q;
}
bool contains(const P&b,const P&s){
 if(b.meta!=s.meta)return false;
 for(int j=0;j<15;j++)for(M t:s.a[j]){
  bool ok=false;for(M u:b.a[j])if((u&t)==t){ok=true;break;}if(!ok)return false;
 }return true;
}
struct Member{vector<F> f;int mark;array<P,8> v;};
vector<Member> basis;
void insert(const vector<F>&f,int mark,const P&p){
 for(auto&b:basis)for(auto&v:b.v)if(contains(p,v))return;
 Member m;m.f=f;m.mark=mark;
 for(int d=0;d<8;d++)m.v[d]=orient(p,d);
 basis.erase(remove_if(basis.begin(),basis.end(),[&](const Member&b){
   for(auto&v:m.v)if(contains(b.v[0],v))return true;return false;
 }),basis.end());
 basis.push_back(move(m));
}
long long tests=0,marks=0;
void disk(int n,const vector<F>&f){
 int nf=f.size(),adj[10]={},touch[16]={},base=0;
 for(int j=0;j<nf;j++){
  for(int a:f[j])touch[j]|=1<<a;
  for(int a:f[j])adj[a]|=touch[j]^(1<<a);
 }
 for(int i=0;i<4;i++)if(pc(adj[i])==2)base|=1<<i;
 if(adj[0]&4)base|=16;if(adj[1]&8)base|=32;
 int N=1<<(2*(n-4)),B=(N+63)/64,K=nf+n-4;
 vector<M> masks(15*N);
 vector<W> bits(15*B*K,0);
 for(int j=0;j<15;j++)for(int k=0;k<N;k++){
  int code=H[j]+(k<<8),cm[4]={};W bit=W(1)<<(k%64);
  for(int i=0;i<n;i++)cm[(code>>(2*i))&3]|=1<<i;
  W* ptr=&bits[(j*B+k/64)*K];
  for(int t=0;t<nf;t++){
   auto[a,b,c]=f[t];int x=(code>>(2*a))&3,y=(code>>(2*b))&3,z=(code>>(2*c))&3;
   if(x!=y&&y!=z&&x!=z)ptr[t]|=bit;
  }
  int m=0;
  for(int i=0;i<n;i++){
   int s=0;for(int c=0;c<4;c++)if(adj[i]&cm[c])s|=1<<c;
   if(i<4)m|=(pc(s)>=3?15:s)<<(4*i);
   else if(pc(s)>=min(pc(adj[i]),3))ptr[nf+i-4]|=bit;
  }masks[j*N+k]=m;
 }
 vector<bool> seen(1<<n);seen[0]=1;
 for(int j=0;j<nf;j++)for(int s=(1<<n)-1;s>=0;s--)if(seen[s])seen[s|touch[j]]=1;
 marks+=1LL<<nf;
 for(int s=(1<<n)-1;s>=0;s--)if(seen[s]){
  tests++;P p;p.meta=base&~(s&15);int mark=0,qs[32],l=0;
  for(int j=0;j<nf;j++)if((s&touch[j])==touch[j]){mark|=1<<j;qs[l++]=j;}
  for(int i=4;i<n;i++)if(!(s>>i&1))qs[l++]=nf+i-4;
  M add=0;for(int i=0;i<4;i++)if(s>>i&1)add|=15<<(4*i);
  for(int j=0;j<15;j++){
   bool full=0;
   for(int b=0;b<B&&!full;b++){
    W avail=N<64?((W(1)<<N)-1):~W(0);
    auto ptr=&bits[(j*B+b)*K];
    for(int t=0;t<l;t++)avail&=ptr[qs[t]];
    while(avail){
     int k=__builtin_ctzll(avail);avail&=avail-1;
     M v=add|masks[j*N+64*b+k];
     if(v==65535){p.a[j].assign(1,v);full=true;break;}
     p.add(j,v);
    }
   }
  }
  insert(f,mark,p);
 }
}
void dump(int n,int count){
 cout<<"through "<<n<<" cores "<<count<<" maximal "<<tests<<" markings "<<marks<<" basis "<<basis.size()<<endl;
 for(auto&b:basis){
  cout<<" ";for(auto f:b.f)for(auto x:f)cout<<x;
  int sz=0;for(auto&r:b.v[0].a)sz+=r.size();
  cout<<" "<<b.mark<<" "<<b.v[0].meta<<" "<<sz<<"\n";
 }cout<<flush;
}
int main(){
 init();int n,nf,last=0,count=0;
 while(cin>>n>>nf){
  if(last&&n!=last)dump(last,count);
  vector<F> f(nf);for(auto&t:f)for(auto&v:t)cin>>v;
  disk(n,f);last=n;count++;
 }dump(last,count);
}
'''
with TemporaryDirectory(dir=".") as tmp:
    w=Path(tmp).resolve()
    (w/"main.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native","main.cpp","-o","check"],cwd=w,check=True)
    with (w/"input").open("w") as out:
        for n in range(4,11):
            for F in disks(n):
                print(n,len(F),*chain.from_iterable(F),file=out)
    with (w/"input").open() as inp:
        subprocess.run(["./check"],cwd=w,stdin=inp,check=True)
```
