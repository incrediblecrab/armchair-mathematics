```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
import subprocess
import numpy as np

def edge(i,j):
    i,j=sorted((i,j))
    return np.uint64(1 << (j*(j-1)//2+i))

def relabel(G,p):
    H=np.zeros_like(G)
    for j in range(len(p)):
        for i in range(j):
            H |= ((G >> np.uint64(j*(j-1)//2+i)) & np.uint64(1))*edge(p[i],p[j])
    return H

@lru_cache(None)
def disks(n,k):
    if k==2: return np.array([1] if n==2 else [],dtype=np.uint64)
    r=edge(0,k-1); parts=[]
    if n>k:
        H=disks(n,k+1)
        parts.append(H[(H&r)==0]|r)
    for t in range(1,k-1):
        for h in range(n-k+1):
            L=disks(t+1+h,t+1); R=disks(n-t-h,k-t)
            if L.size and R.size:
                L=relabel(L,list(range(t+1))+list(range(k,k+h)))
                R=relabel(R,list(range(t,k))+list(range(k+h,n)))
                parts.append((L[:,None]|R[None,:]|r).ravel())
    return np.concatenate(parts) if parts else np.array([],dtype=np.uint64)

src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int pc(int x){return __builtin_popcount(x);}
int lo(int x){return __builtin_ctz(x);}
U edge(int i,int j){if(i>j)swap(i,j);return 1ULL<<(j*(j-1)/2+i);}
int A[13],opp[13][13],n;
void decode(U g){
 memset(A,0,sizeof A);
 for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(g&edge(i,j)){
   A[i]|=1<<j; A[j]|=1<<i;
 }
}
void faces(U g){
 decode(g);A[n]=15;for(int i=0;i<4;i++)A[i]|=1<<n;
 memset(opp,0,sizeof opp);
 for(int k=2;k<=n;k++)for(int j=1;j<k;j++)if(A[k]>>j&1){
  for(int m=A[k]&A[j]&((1<<j)-1);m;m&=m-1){
   int i=lo(m),rest=((2<<n)-1)^((1<<i)|(1<<j)|(1<<k));
   int seen=rest&-rest,q=seen;
   while(q){int v=lo(q);q&=q-1;int add=A[v]&rest&~seen;seen|=add;q|=add;}
   if(seen==rest){
    opp[i][j]|=1<<k;opp[j][i]|=1<<k;opp[k][j]|=1<<i;
    opp[j][k]|=1<<i;opp[i][k]|=1<<j;opp[k][i]|=1<<j;
   }
  }
 }
}
int perm(int s,int j){return ((s&3)+(s<4?j:-j)+8)&3;}
U rooted(int s){
 int id[13],seen[13]={},b[4];fill(id,id+13,-1);
 for(int i=0;i<4;i++){b[i]=perm(s,i);id[b[i]]=i;}
 int next=4;
 struct T{int u,v,p;};T q[128];int h=0,t=0;
 for(int i=0;i<4;i++)q[t++]={b[i],b[(i+1)%4],n};
 while(h<t){
  auto [u,v,p]=q[h++];if(seen[u]>>v&1)continue;
  seen[u]|=1<<v;seen[v]|=1<<u;
  int m=opp[u][v]^(1<<p);assert(pc(m)==1);int k=lo(m);assert(k!=n);
  if(id[k]<0)id[k]=next++;
  q[t++]={u,k,v};q[t++]={k,v,u};
 }
 assert(next==n);U g=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(A[i]>>j&1)g|=edge(id[i],id[j]);
 return g;
}

using Four=array<int,4>;
vector<Four> pat; vector<int> Q,X,below[5000],tr[8];
int lookup[15][65536],D,W;
int nib(int x,int j){return (x>>(4*j))&15;}
int sat(int m){return pc(m)>=3?15:m;}
void setup(){
 for(int b=0;b<=1;b++)for(int c=0;c<=b+1;c++)for(int d=0;d<=max(b,c)+1;d++)
  pat.push_back({0,b,c,d});
 memset(lookup,-1,sizeof lookup);
 for(int q=0;q<15;q++)for(int x=0;x<65536;x++){
  bool ok=true;auto p=pat[q];
  for(int j=0;j<4;j++){
   int m=nib(x,j),base=(1<<p[(j+1)&3])|(1<<p[(j+3)&3]);
   if((m&base)!=base||sat(m)!=m)ok=false;
  }
  if(ok){lookup[q][x]=D++;Q.push_back(q);X.push_back(x);}
 }
 assert(D<5000);W=(D+63)/64;
 for(int i=0;i<D;i++){
  int x=X[i],q=Q[i];
  for(int j=0;j<4;j++)for(int a=1;a<15;a++)if(a!=nib(x,j)&&(a&nib(x,j))==a){
   int id=lookup[q][x^((a^nib(x,j))<<(4*j))];
   if(id>=0){assert(id<i);below[i].push_back(id);}
  }
  for(int s=0;s<8;s++){
   Four p,cm={-1,-1,-1,-1};int next=0,y=0;
   for(int j=0;j<4;j++){
    int c=pat[q][perm(s,j)];if(cm[c]<0)cm[c]=next++;p[j]=cm[c];
   }
   for(int j=0;j<4;j++)if(cm[j]<0)cm[j]=next++;
   for(int j=0;j<4;j++)for(int c=0;c<4;c++)
    if(nib(x,perm(s,j))>>c&1)y|=1<<(4*j+cm[c]);
   int t=find(pat.begin(),pat.end(),p)-pat.begin();
   int id=lookup[t][y];assert(id>=0);tr[s].push_back(id);
  }
 }
 for(int q=0;q<15;q++)for(int x=0;x<65536;x++){
  int y=0;for(int j=0;j<4;j++)y|=sat(nib(x,j))<<(4*j);
  lookup[q][x]=lookup[q][y];
 }
 printf("boundary request bits %d\n",D);
}
int neq[12],ord[12],early[12],chk[12][12],cnt[12],P[4],*mapq;
vector<unsigned char> have;
uint64_t leaves=0;
int mask4(int a){
 return !!(P[0]&a) | ((!!(P[1]&a))<<1) | ((!!(P[2]&a))<<2) | ((!!(P[3]&a))<<3);
}
bool valid(int d){
 for(int i=0;i<cnt[d];i++)if(pc(mask4(chk[d][i]))<3)return false;
 return true;
}
void dfs(int d){
 if(d==n){
  int x=mask4(A[0])|(mask4(A[1])<<4)|(mask4(A[2])<<8)|(mask4(A[3])<<12);
  have[mapq[x]]=1;leaves++;return;
 }
 int v=ord[d],bit=1<<v;
 for(int c=0;c<4;c++)if(!(P[c]&early[d])){
  P[c]^=bit;if(valid(d))dfs(d+1);P[c]^=bit;
 }
}
void table(U g){
 decode(g);memset(neq,0,sizeof neq);memset(cnt,0,sizeof cnt);
 for(int v=4;v<n;v++)if(pc(A[v])==3)
  for(int m=A[v];m;m&=m-1){int i=lo(m);neq[i]|=A[v]^(1<<i);}
 int used=15;
 for(int d=4;d<n;d++){
  int best=-1,score=-1;
  for(int v=4;v<n;v++)if(!(used>>v&1)){
   int s=12*pc(neq[v]&used);
   for(int j=4;j<n;j++)if((A[j]>>v&1)&&pc(A[j])>3){
    int rem=pc(A[j]&~used);s+=rem==1?11:rem==2?3:1;
   }
   if(s>score)score=s,best=v;
  }
  ord[d]=best;early[d]=neq[best]&used;used|=1<<best;
  for(int j=4;j<n;j++)if(pc(A[j])>3&&(A[j]>>best&1)&&!(A[j]&~used))
   chk[d][cnt[d]++]=A[j];
 }
 for(int j=4;j<n;j++)if(pc(A[j])>3&&!(A[j]&~15))chk[3][cnt[3]++]=A[j];
 have.assign(D,0);
 for(int q=0;q<15;q++){
  memset(P,0,sizeof P);bool ok=true;
  for(int j=0;j<4;j++){int c=pat[q][j];if(P[c]&neq[j])ok=false;P[c]|=1<<j;}
  mapq=lookup[q];if(ok&&valid(3))dfs(4);
 }
 for(int i=D-1;i>=0;i--)if(have[i])for(int j:below[i])have[j]=1;
}
struct Profile{vector<U> bits;U graph;int s;};
vector<Profile> mins;
bool sub(const vector<U>& a,const vector<U>& b){
 for(int j=0;j<W;j++)if(a[j]&~b[j])return false;return true;
}
void reduce(U g){
 for(int s=0;s<8;s++){
  vector<U> b(W);
  for(int i=0;i<D;i++)if(have[i]){
   int j=tr[s][i];b[j>>6]|=1ULL<<(j&63);
  }
  bool dom=false;for(auto& p:mins)if(sub(p.bits,b)){dom=true;break;}
  if(dom){if(!s)return;continue;}
  mins.erase(remove_if(mins.begin(),mins.end(),[&](const Profile&p){return sub(b,p.bits);}),mins.end());
  mins.push_back({move(b),g,s});
 }
}
int main(){
 setbuf(stdout,nullptr);setup();auto begin=chrono::steady_clock::now();
 for(n=4;n<=11;n++){
  unordered_set<U> seen;U g;int raw=0,reps=0;FILE*f=fopen(("q"+to_string(n)).c_str(),"rb");assert(f);
  while(fread(&g,8,1,f)){
   ++raw;faces(g);U r=rooted(0);if(seen.count(r))continue;
   seen.insert(r);for(int s=1;s<8;s++)seen.insert(rooted(s));++reps;
   table(r);reduce(r);
  }
  assert((int)seen.size()==raw);fclose(f);
  printf("order %d oriented %d orbits %d cumulative minima %zu cumulative leaves %llu time %.2f\n",
    n,raw,reps,mins.size(),(unsigned long long)leaves,chrono::duration<double>(chrono::steady_clock::now()-begin).count());
  map<U,int> codes;for(auto&p:mins)codes[p.graph]|=1<<p.s;
  printf("codes and orientation bitsets:");for(auto [g,s]:codes)printf(" %llu:%d",(unsigned long long)g,s);puts("");
 }
}
'''
with TemporaryDirectory() as tmp:
    w=Path(tmp)
    (w/"calc.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","calc.cpp","-o","calc"],cwd=w,check=True)
    for n in range(4,12): disks(n,4).tofile(w/f"q{n}")
    subprocess.run(["./calc"],cwd=w,check=True)
```
