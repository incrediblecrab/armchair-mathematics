```python
import itertools as I, subprocess, tempfile, time
from pathlib import Path
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def dih(n):
    return [tuple((a+s*i)%n for i in range(n)) for a in range(n) for s in (1,-1)]
@lru_cache(None)
def words(n):
    seen=set(); ans=[]
    for k in range(6):
        for pos in I.combinations(range(n),k):
            w=tuple(int(i in pos) for i in range(n))
            if w not in seen:
                orb={tuple(w[i] for i in d) for d in dih(n)}
                seen.update(orb); ans.append(min(orb))
    return sorted(ans)
def shapes(n,k,lo=()):
    if n==0:
        if k==0: yield ()
        return
    for t in range(max(3,len(lo)),n+1):
        if 0<n-t<3: continue
        for w in words(t):
            if t==len(lo) and w<lo: continue
            if 0<=k-sum(w)<=n-t:
                for s in shapes(n-t,k-sum(w),w): yield (w,)+s
P=list(I.permutations(range(5)))
sg=[(2,3,0,1,4),(1,0,3,2,4)]
@lru_cache(None)
def reps(gs):
    seen=set(); ans=[]
    for p in P:
        if p in seen: continue
        ans.append(p); seen.add(p); st=[p]
        while st:
            x=st.pop()
            for y in [tuple(x[j] for j in g) for g in gs]+[tuple(g[j] for j in x) for g in sg]:
                if y not in seen: seen.add(y);st.append(y)
    return ans
def orders(s):
    off=0; gs=set(); identity=tuple(range(5))
    for ix,w in enumerate(s):
        a=[i for i,f in enumerate(w) if f]; k=len(a)
        for d in dih(len(w)):
            if all(w[i]==w[d[i]] for i in range(len(w))):
                g=list(identity)
                for j,i in enumerate(a): g[off+j]=off+a.index(d[i])
                gs.add(tuple(g))
        if k and ix and s[ix-1]==w:
            g=list(identity);g[off-k:off],g[off:off+k]=g[off:off+k],g[off-k:off];gs.add(tuple(g))
        off+=k
    return reps(tuple(sorted(gs-{identity})))
ss=sorted(shapes(17,5),key=lambda s:(-len(s),tuple(map(len,s)),s))
ps=reps(()); rows=list(ps)
for s in ss:
    marks=[]; free=[]; ns=[]; off=0
    for w in s:
        for i,b in enumerate(w):
            (marks if b else free).append(off+i)
            ns.extend([off+(i-1)%len(w),off+(i+1)%len(w)])
        off+=len(w)
    rows.append([sum(1<<ps.index(p) for p in orders(s)),*marks,*free,*ns])
assert len(ss)==1990 and sum(row[0].bit_count() for row in rows[30:])==32679
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
using U=uint32_t;using L=long long;using D=array<unsigned char,17>;
int lo(U a){return __builtin_ctz(a);}int pc(U a){return __builtin_popcount(a);}
bool two(int a,int b,int c){return (a==b)+(a==c)+(b==c)==1;}
int ends[5][2]={{0,2},{0,3},{1,2},{1,3},{2,3}},perm[30][5],digit[4][4];
bool accept[248832]; U masks[371293]; uint16_t gac[2][65536];
void prep(){
 int h=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)digit[a][b]=h++;
 for(int i=0;i<262144;i++){
  int c[9];for(int j=0;j<9;j++)c[j]=i>>(2*j)&3;
  if(c[0]==c[1]||!two(c[1],c[4],c[5])||!two(c[0],c[6],c[7])||!two(c[4],c[6],c[8])||!two(c[5],c[7],c[8]))continue;
  int ds[5][4];bool ok=true;
  for(int j=0;j<5;j++){
   int a=c[ends[j][0]],b=c[ends[j][1]],s=c[4+j],n=0;
   if(a==s||b==s){ok=false;break;}
   for(int x=0;x<4;x++)if(x!=s&&two(a,b,x))for(int y=0;y<4;y++)if(y!=s&&y!=x)ds[j][n++]=digit[x][y];
   assert(n==4);
  }
  if(ok)for(int t=0;t<1024;t++){int z=0;for(int j=0;j<5;j++)z=z*12+ds[j][t>>(2*j)&3];accept[z]=1;}
 }
 for(int z=0;z<371293;z++){
  int r=z,m=1,d[5],wild=0;
  for(int j=4;j>=0;j--,m*=13){d[j]=r%13;r/=13;if(d[j]==12)wild=m;}
  if(wild){for(int i=1;i<=12;i++)masks[z]|=masks[z-i*wild];}
  else for(int p=0;p<30;p++){
   int a[5];for(int j=0;j<5;j++)a[perm[p][j]]=d[j];
   int i=0;for(int j:a)i=12*i+j;if(accept[i])masks[z]|=1u<<p;
  }
 }
 for(int k=0;k<2;k++)for(int i=0;i<65536;i++){
  int c[4];bool done=false;
  for(int j=0;j<4;j++){
   int x=i>>(4*j)&15;if(!x){done=true;break;}
   if(x&(x-1)){gac[k][i]=gac[k][i-((x&-x)<<(4*j))]|gac[k][i-((x&(x-1))<<(4*j))];done=true;break;}
   c[j]=lo(x);
  }
  if(!done&&c[0]!=c[1]&&c[0]!=c[2]&&(k||(c[0]!=c[3]&&two(c[1],c[2],c[3]))))gac[k][i]=i;
 }
}
int markv[5],fr[12],cn[17][2],mate[17],isMark[17],grp[12],si;
U orderMask,legal[12],okmate[12],todo[10395],inc[17];unsigned char cur[12],mat[10395][12];
int steps[13]={1,0,1,0,3,0,15,0,105,0,945,0,10395};
struct UF{int p[26];UF(){for(int i=0;i<26;i++)p[i]=i;}
 int root(int i){while(i!=p[i])i=p[i];return i;}void link(int i,int j){p[root(i)]=root(j);}};
L nmat,searches,wits,fails,unc,tree,capdead;
void init(U left,int id,int d,UF f){
 if(!left){for(int i:grp)if(f.root(i)!=f.root(25))return;
 todo[id]=orderMask;memcpy(mat[id],cur,12);nmat++;return;}
 int u=lo(left);U r=left&(left-1);int mult=steps[pc(r)-1];
 for(U q=r&legal[u];q;q&=q-1){int v=lo(q);U b=1u<<v;auto h=f;h.link(grp[u],grp[v]);cur[d]=u;cur[d+1]=v;init(r^b,id+mult*pc(r&(b-1)),d+2,h);}
}
void cut(U left,int id,U mask){
 if(!left){todo[id]&=~mask;return;}
 int u=lo(left);U r=left&(left-1);int mult=steps[pc(r)-1];
 for(U q=r&okmate[u];q;q&=q-1){int v=lo(q);U b=1u<<v;cut(r^b,id+mult*pc(r&(b-1)),mask);}
}
void caps(D d,U pending,int id){
 while(pending){
  int v=lo(pending);pending&=pending-1;int a=cn[v][0],b=cn[v][1],m=mate[v],k=isMark[v];
  int s=d[v]+(d[a]<<4)+(d[b]<<8)+((k?1:d[m])<<12),t=gac[k][s];if(!t)return;
  if(s!=t){
   int vs[4]={v,a,b,m};for(int j=0;j<4-k;j++,t>>=4){int u=vs[j];if(d[u]!=(t&15)){d[u]=t&15;pending|=inc[u];}}
   pending&=~(1u<<v);
  }
 }
 int sig=0;
 for(int v:markv){
  int s=d[v],a=d[cn[v][0]],b=d[cn[v][1]],z=12;
  if(!(s&(s-1))&&!(a&(a-1))&&!(b&(b-1)))z=digit[lo(s)][lo(a==b?a:15^s^a^b)];
  sig=13*sig+z;
 }
 if(!(masks[sig]&todo[id]))return;
 int x=-1,k=5;
 for(int i=0;i<17;i++)if(pc(d[i])>1&&pc(d[i])<k){k=pc(d[i]);x=i;if(k==2)break;}
 if(x>=0){
  for(int q=d[x];q&&todo[id];q&=q-1){d[x]=q&-q;caps(d,inc[x],id);}
  return;
 }
 int allow[17];for(int v=0;v<17;v++){int a=d[cn[v][0]],b=d[cn[v][1]];
 assert(a!=d[v]&&b!=d[v]);allow[v]=a==b?15^d[v]^a:a|b;
 if(!isMark[v])assert(allow[v]&d[mate[v]]);}
 for(int i=0;i<12;i++){
  int u=fr[i];U z=0;for(U q=legal[i];q;q&=q-1){int j=lo(q),v=fr[j];if((allow[u]&d[v])&&(allow[v]&d[u]))z|=1u<<j;}okmate[i]=z;
 }
 U mask=masks[sig]&orderMask;cut(4095,0,mask);assert(!(todo[id]&mask));wits++;
}
// Unrestricted search: equality lookahead under a partial used-plus-fresh assignment.
struct Part{
 int r[26];U neq[26];
 Part(){for(int i=0;i<26;i++)r[i]=i;memset(neq,0,sizeof neq);}
 void diff(int a,int b){neq[a]|=1u<<b;neq[b]|=1u<<a;}
 void merge(int a,int b){
  if(a==b)return;
  for(int &v:r)if(v==b)v=a;
  neq[a]|=neq[b];
  for(U z=neq[b];z;z&=z-1)neq[lo(z)]|=1u<<a;
 }
};
int N[26][3],deg[26],colour[26],guide[26];L depth[27];
void edge(int u,int v){assert(deg[u]<3&&deg[v]<3);N[u][deg[u]++]=v;N[v][deg[v]++]=u;}
bool pairsearch(Part e,U pending){
 tree++;
 while(pending){
  int best=-1,nopt=4;U opts=0;
  for(U q=pending;q;q&=q-1){
   int i=lo(q),t[3];for(int j=0;j<3;j++)t[j]=e.r[N[i][j]];
   U o=0;
   for(int j=0;j<3;j++){int a=t[(j+1)%3],b=t[(j+2)%3],s=t[j];if(a!=s&&b!=s&&!(e.neq[a]&(1u<<b)))o|=1u<<j;}
   if(!o)return false;
   if(pc(o)<nopt){best=i;opts=o;nopt=pc(o);if(nopt==1)break;}
  }
  pending^=1u<<best;
  for(;opts;opts&=opts-1){
   int j=lo(opts),a=e.r[N[best][(j+1)%3]],b=e.r[N[best][(j+2)%3]],s=e.r[N[best][j]];
   if(nopt==1){e.merge(a,b);e.diff(a,s);break;}
   auto h=e;h.merge(a,b);h.diff(a,s);if(pairsearch(h,pending))return true;
  }
  if(nopt>1)return false;
 }
 memcpy(guide,e.r,sizeof guide);return true;
}
bool fresh(int d,int k,int size,U triples,int K,bool look){
 depth[d]++;if(d==size)return true;
 int x=-1,sz=99,score=-1;U opts=0;
 for(int v=0;v<size;v++)if(colour[v]<0){
  U o=(1u<<min(K,k+1))-1;int sc=0;
  for(int j=0;j<deg[v];j++){
   int u=N[v][j];if(colour[u]>=0){o&=~(1u<<colour[u]);sc+=2;}
   if(!(triples&(1u<<u)))continue;
   int t[2],h=0;for(int w:N[u])if(w!=v)t[h++]=colour[w];
   int a=t[0],b=t[1];if(a>=0&&b>=0){if(a==b)o&=~(1u<<a);else o&=(1u<<a)|(1u<<b);sc+=4;}else if(a>=0||b>=0)sc++;
  }
  if(!o)return false;
  if(pc(o)<sz||(pc(o)==sz&&sc>score)){x=v;sz=pc(o);score=sc;opts=o;}
 }
 for(;opts;opts&=opts-1){
  int c=lo(opts);colour[x]=c;
  if(look && d==1){
   Part h;for(int v=0;v<size;v++)for(int j=0;j<deg[v];j++)h.diff(v,N[v][j]);
   for(int v=0;v<size;v++)if(v!=x&&colour[v]>=0){if(colour[v]==c){if(h.neq[v]&(1u<<x))goto reject;h.merge(v,x);}else h.diff(v,x);}
   if(!pairsearch(h,triples))goto reject;
  }
  if(fresh(d+1,max(k,c+1),size,triples,K,look))return true;
  reject:;
 }
 colour[x]=-1;return false;
}
void makegraph(int p){
 memset(deg,0,sizeof deg);
 for(int v=0;v<17;v++)edge(v,cn[v][1]);
 for(int v:fr)if(v<mate[v])edge(v,mate[v]);
 if(p>=0){edge(17,18);for(int j=0;j<5;j++){edge(17+ends[j][0],21+j);edge(17+ends[j][1],21+j);edge(markv[j],21+perm[p][j]);}}
}
bool untest(int p){
 makegraph(p);int size=p<0?17:26;U triples=0;for(int v=0;v<size;v++)if(deg[v]==3)triples|=1u<<v;
 fill(colour,colour+26,-1);memset(depth,0,sizeof depth);
 bool ok=fresh(0,0,size,triples,size,true);for(L n:depth)unc+=n;
 if(ok)for(int v=0;v<size;v++){for(int j=0;j<deg[v];j++)assert(colour[v]!=colour[N[v][j]]);if(deg[v]==3)assert(two(colour[N[v][0]],colour[N[v][1]],colour[N[v][2]]));}
 return ok;
}
void work(){
 memset(todo,0,sizeof todo);memset(legal,0,sizeof legal);memset(isMark,0,sizeof isMark);UF f;
 for(int v=0;v<17;v++)f.link(v,cn[v][1]);for(int v:markv){f.link(25,v);isMark[v]=1;mate[v]=v;}
 for(int i=0;i<12;i++){int v=fr[i];grp[i]=f.root(v);for(int j=0;j<12;j++)if(fr[j]!=v&&fr[j]!=cn[v][0]&&fr[j]!=cn[v][1])legal[i]|=1u<<j;}
 nmat=searches=wits=fails=unc=tree=capdead=0;init(4095,0,0,f);
 for(int id=0;id<10395;id++)if(todo[id]){
  searches++;
  for(int j=0;j<12;j+=2){int a=fr[mat[id][j]],b=fr[mat[id][j+1]];mate[a]=b;mate[b]=a;}
  for(int v=0;v<17;v++)inc[v]=(1u<<v)|(1u<<cn[v][0])|(1u<<cn[v][1])|(1u<<mate[v]);
  D d;d.fill(15);d[0]=1;d[cn[0][1]]=2;caps(d,131071,id);
  if(!todo[id])continue;
  fails+=pc(todo[id]);
  if(!untest(-1)){capdead+=pc(todo[id]);todo[id]=0;continue;}
  for(U q=todo[id];q;q&=q-1){int p=lo(q);if(untest(p)){
   printf("CANDIDATE %d %d %d\nEDGES",si,p,id);
   for(int v=0;v<26;v++)for(int u:N[v])if(v<u)printf(" %d,%d",v,u);
   printf("\nCOLOURS");for(int a:colour)printf(" %d",a);
   fill(colour,colour+26,-1);memset(depth,0,sizeof depth);assert(!fresh(0,0,26,(1u<<26)-1,4,false));
   printf("\nFOUR DFS");for(L n:depth)printf(" %lld",n);puts("");fflush(stdout);exit(42);
  }}todo[id]=0;
 }
}
int main(int argc,char**argv){
 for(auto &p:perm)for(int &v:p)assert(scanf("%d",&v)==1);prep();
 for(si=0;scanf("%u",&orderMask)==1;si++){
  for(int &v:markv)assert(scanf("%d",&v)==1);for(int &v:fr)assert(scanf("%d",&v)==1);
  for(auto &n:cn)for(int &v:n)assert(scanf("%d",&v)==1);
  if(si<atoi(argv[1])||si>=atoi(argv[2]))continue;
  work();printf("R %d %d %lld %lld %lld %lld %lld %lld %lld\n",si,pc(orderMask),nmat,searches,wits,fails,capdead,unc,tree);fflush(stdout);
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"f.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(w/"f.cpp"),"-o",str(w/"f")],check=True)
    data="\n".join(" ".join(map(str,row)) for row in rows).encode()+b"\n"
    try:
        r=subprocess.run([str(w/"f"),"0","1990"],input=data,capture_output=True,timeout=247)
        out=r.stdout;print("exit",r.returncode,r.stderr.decode()[-1500:])
    except subprocess.TimeoutExpired as ex:
        out=ex.stdout or b"";print("time slice exhausted")
    totals=Counter();types={}; first=Counter(); last=-1
    for line in out.decode().splitlines():
        if not line.startswith("R "): print(line);continue
        i,o,m,s,wit,f,cap,u,t=map(int,line.split()[1:]);last=i
        z=dict(shapes=1,orders=o,pairs=o*m,cap_searches=s,witnesses=wit,four_failures=f,cap_impossible=cap,fresh_nodes=u,equality_nodes=t)
        totals.update(z);types.setdefault(tuple(map(len,ss[i])),Counter()).update(z)
        if i<=27:first.update(z)
    print("last",last,"totals",dict(totals),"previous-overlap",dict(first))
    for k,v in types.items():print(k,dict(v))
```
