```python
from pathlib import Path
import tempfile, subprocess, time, zlib, base64

start = time.monotonic()
old = Path("h24-shards-f8y709i3/s.cpp")
w = Path(tempfile.mkdtemp(prefix="h24-continue-", dir=".")).resolve()
if old.is_file():
    src = old.read_text()
    assert "if(!p.solve(B(n)-1)){tot[res][2]++;return;}" in src
    src = src.replace("void classify(){", r'''
void rejected(){
    printf("NO %d ",res);putchar(n+63);
    int h=0,k=0;for(int v=1;v<n;v++)for(int u=0;u<v;u++){
        h=2*h+bool(A[v]&B(u));if(++k==6){putchar(h+63);h=k=0;}
    }
    if(k)putchar((h<<(6-k))+63);puts("");
}
void classify(){''').replace("tot[res][2]++;return;", "tot[res][2]++;rejected();return;")
else:
    src = r'''
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
using namespace std;
using U=uint32_t;
int n,lo,hi,modulus,res,deg[32],adj[32][3],code[32];
bool active;
long long pref,cnt[1024][4];
U A[32];
U B(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int bit(U x){return __builtin_ctz(x);}
int pack(int a,int b,int c){
 if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);
 return (a<<10)+(b<<5)+c;
}
void edge(int u,int v){adj[u][deg[u]++]=v;adj[v][deg[v]++]=u;A[u]|=B(v);A[v]|=B(u);}
void undo(int u,int v){--deg[u];--deg[v];A[u]^=B(v);A[v]^=B(u);}
struct Canon{
 int l[32],r[32];
 void put(int p,int v){l[v]=p;r[p]=v;}
 bool lessrow(int i,int k,int stop){
  if(i==stop)return false;
  int v=r[i],z[3],f[3],t=0;
  if(deg[v]<3)return false;
  for(int j=0;j<3;j++){
   int u=adj[v][j];z[j]=l[u];if(z[j]<0){z[j]=k+t;f[t++]=u;}
  }
  int d=pack(z[0],z[1],z[2])-code[i];if(d)return d<0;
  if(i+1==stop)return false;
  if(t==0)return lessrow(i+1,k,stop);
  for(int j=0;j<t;j++)put(k+j,f[j]);
  if(lessrow(i+1,k+t,stop))return true;
  if(t==2){
   put(k,f[1]);put(k+1,f[0]);
   if(lessrow(i+1,k+2,stop))return true;
  }
  for(int j=0;j<t;j++)l[f[j]]=-1;
  return false;
 }
 bool bad(int stop,int top){
  memset(l,-1,sizeof l);
  for(int v=0;v<top;v++)if(deg[v]==3){
   put(0,v);
   for(int j=0;j<3;j++){
    int a=adj[v][j],b=adj[v][(j+1)%3],c=adj[v][(j+2)%3];
    if(deg[a]!=3)continue;
    put(1,a);put(2,b);put(3,c);if(lessrow(1,4,stop))return true;
    put(2,c);put(3,b);if(lessrow(1,4,stop))return true;
    l[a]=l[b]=l[c]=-1;
   }
   l[v]=-1;
  }
  return false;
 }
};
bool forbidden(){
 if(!(A[1]&B(2)))return false;
 for(int x=0;x<n;x++)for(int y:adj[x])if(y>x){
  for(U t=A[x]&A[y];t;t&=t-1){
   int z=bit(t);if(z<=y)continue;
   U tri=B(x)|B(y)|B(z);
   int f[3]={bit(A[x]&~tri),bit(A[y]&~tri),bit(A[z]&~tri)};
   U m=B(f[0])|B(f[1])|B(f[2]);if(pc(m)!=3)continue;
   for(int i=0;i<3;i++){
    int a=f[(i+1)%3],b=f[(i+2)%3],c=f[i];
    if((A[c]&B(a))&&(A[c]&B(b))&&(A[a]&A[b]&~(tri|m)))return true;
   }
  }
 }
 return false;
}
int c[32],nt[32],pp[32][3],qq[32][3],tab[16];
bool col(int v,int cap){
 if(v==n)return true;
 int d=cap&~(c[adj[v][0]]|c[adj[v][1]]|c[adj[v][2]]);
 for(int j=0;j<nt[v];j++)d&=tab[c[pp[v][j]]|c[qq[v][j]]];
 while(d){int b=d&-d;d-=b;c[v]=b;if(col(v+1,b==4?15:cap))return true;}
 c[v]=0;return false;
}
bool four(){
 memset(nt,0,sizeof nt);memset(c,0,sizeof c);
 for(auto &e:adj){
  if(&e-adj>=n)break;
  int a=e[0],b=e[1],d=e[2];
  if(a>=b||b>=d)abort();
  int j=nt[d]++;pp[d][j]=a;qq[d][j]=b;
 }
 c[0]=1;c[1]=2;
 if(!col(2,7))return false;
 for(int v=0;v<n;v++){int m=0;for(int u:adj[v])m|=c[u];if(pc(m)!=2||(c[v]&m))abort();}
 return true;
}
struct P{
 int id[32];U ne[32];
 bool solve(U todo){
  if(!todo){
   for(int v=0;v<n;v++){U m=0;for(int u:adj[v])m|=B(id[u]);if(pc(m)!=2||(m&B(id[v])))abort();}
   return true;
  }
  int best=4,w=-1,mask=0;
  for(U s=todo;s;s&=s-1){
   int v=bit(s),m=0;
   for(int j=0;j<3;j++){
    int a=id[adj[v][(j+1)%3]],b=id[adj[v][(j+2)%3]],k=id[adj[v][j]];
    if(k!=a&&k!=b&&!(ne[a]&B(b)))m|=B(j);
   }
   if(!m)return false;
   if(pc(m)<best){best=pc(m);w=v;mask=m;if(best==1)break;}
  }
  for(;mask;mask&=mask-1){
   P q=*this;int j=bit(mask),a=id[adj[w][(j+1)%3]],b=id[adj[w][(j+2)%3]],k=id[adj[w][j]];
   if(a!=b){
    q.ne[a]|=q.ne[b];
    for(int i=0;i<n;i++){
     if(q.id[i]==b)q.id[i]=a;
     if(q.ne[i]&B(b))q.ne[i]=(q.ne[i]^B(b))|B(a);
    }
   }
   q.ne[a]|=B(k);q.ne[k]|=B(a);
   if(q.solve(todo^B(w))){*this=q;return true;}
  }
  return false;
 }
};
void classify(){
 if(forbidden()){cnt[res][0]++;return;}
 if(four()){cnt[res][1]++;return;}
 P p={};for(int i=0;i<n;i++){p.id[i]=i;p.ne[i]=A[i];}
 bool hit=p.solve(B(n)-1);cnt[res][hit?3:2]++;
 printf("%s %d ",hit?"HIT":"NO",res);putchar(n+63);
 int h=0,k=0;
 for(int v=1;v<n;v++)for(int u=0;u<v;u++){
  h=2*h+bool(A[v]&B(u));if(++k==6){putchar(h+63);h=k=0;}
 }
 if(k)putchar((h<<(6-k))+63);
 if(hit){printf(" colours=");for(int i=0;i<n;i++)printf("%s%d",i?",":"",p.id[i]);}
 puts("");fflush(stdout);
}
void grow(int i,int top);
void advance(int i,int top){code[i]=pack(adj[i][0],adj[i][1],adj[i][2]);grow(i+1,top);}
void choose(int i,int top,int d,int j){
 if(!d){advance(i,top);return;}
 for(int v=j;v<top;v++)if(deg[v]<3){edge(i,v);choose(i,top,d-1,v+1);undo(i,v);}
 if(top+d<=n){
  for(int k=0;k<d;k++)edge(i,top+k);
  advance(i,top+d);
  for(int k=d-1;k>=0;k--)undo(i,top+k);
 }
}
void descend(int i,int top){
 if(i==n||(i>=4&&(i<=10||!(i%2)))){Canon h;if(h.bad(i,top))return;}
 if(i==n)classify();else choose(i,top,3-deg[i],i+1);
}
void grow(int i,int top){
 while(i<top&&deg[i]==3){code[i]=pack(adj[i][0],adj[i][1],adj[i][2]);i++;}
 if(i==top&&top<n)return;
 if(!active&&(i>=10||i==n)){
  res=pref++%modulus;
  if(res<lo||res>=hi)return;
  active=true;descend(i,top);active=false;
 }else descend(i,top);
}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 n=atoi(argv[1]);modulus=atoi(argv[2]);lo=atoi(argv[3]);hi=atoi(argv[4]);
 if(n<4||n>30||modulus<1||modulus>1024||lo<0||hi>modulus||lo>=hi)return 2;
 for(int m=0;m<16;m++)tab[m]=pc(m)==1?15^m:m;
 for(int k=1;k<=3;k++)edge(0,k);
 code[0]=pack(1,2,3);grow(1,4);
 for(int i=lo;i<hi;i++)printf("S %d %d %lld %lld %lld %lld %lld\n",n,i,pref,cnt[i][0],cnt[i][1],cnt[i][2],cnt[i][3]);
}
'''
(w/"s.cpp").write_text(src)
subprocess.run(["g++","-O3","-march=native","-std=c++17",str(w/"s.cpp"),"-o",str(w/"s")],check=True)
print("workspace",w,"previous source persisted:",old.is_file(),flush=True)
if not old.is_file():
    print("portable source (zlib/base85):",base64.b85encode(zlib.compress(src.encode(),9)).decode(),flush=True)

def shard(s, timeout):
    p = subprocess.run([str(w/"s"),"24","256",str(s),str(s+1)], capture_output=True,
                       text=True,check=True,timeout=timeout)
    other = []
    for line in p.stdout.splitlines():
        if line.startswith("S "):
            n,r,prefix,*row = map(int,line.split()[1:])
            assert (n,r,prefix)==(24,s,5691)
        else:
            assert line.startswith(("NO ","HIT "))
            other.append(line)
    assert sum(line.startswith("NO ") for line in other)==row[2]
    assert sum(line.startswith("HIT ") for line in other)==row[3]
    return row, other

assert shard(0,40)[0]==[28,156309,0,0]
first = 37
total = [0]*4
done = first
for s in range(first,256):
    left = 285-(time.monotonic()-start)
    if left < 6: break
    try:
        row,special = shard(s,left)
    except subprocess.TimeoutExpired as e:
        if e.stdout:
            print("partial residue diagnostic, not counted:",e.stdout,flush=True)
        break
    done = s+1
    total = [a+b for a,b in zip(total,row)]
    with (w/"rows.txt").open("a") as out:
        print(s,*row,file=out)
        for line in special: print(line,file=out)
    for line in special: print(line,flush=True)
    if s%8==7 or special: print("through",s,"block cumulative",total,flush=True)
    if row[-1]: break
print("complete interval",first,done,"FFqbG/four/unrestricted-no/hit",total,
      "graphs",sum(total),"seconds",round(time.monotonic()-start,1),flush=True)
```
