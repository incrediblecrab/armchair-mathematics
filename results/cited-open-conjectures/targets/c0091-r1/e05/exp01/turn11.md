```python
import itertools as I, subprocess, tempfile
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

def fragments():
    yield 4,[(0,1),(1,2),(2,3),(3,0)]
    layer=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in (2,4,6,8):
        new=[]; buckets=defaultdict(list)
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=str(m))
            k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if not any(nx.is_isomorphic(G,H,edge_match=lambda a,b:a['m']==b['m']) for H in buckets[k]):
                new.append(E); buckets[k].append(G)
        for E in layer:
            B=sorted(set(E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=m)
            perms={tuple(B.index(tuple(sorted((p[a],p[b])))) for a,b in B)
                   for p in nx.algorithms.isomorphism.GraphMatcher(
                       G,G,edge_match=lambda a,b:a['m']==b['m']).isomorphisms_iter()}
            seen=set()
            for sub in I.combinations_with_replacement(range(len(E)),4):
                z=Counter(sub); groups=defaultdict(list)
                for i,e in enumerate(E): groups[e].append(z[i])
                key=tuple(tuple(sorted(groups[e])) for e in B)
                if key in seen or any((a==b and min(L)<2) or L.count(0)>1 for (a,b),L in zip(B,key)):continue
                seen.update(tuple(key[i] for i in p) for p in perms)
                edges=[]; t=n
                for (a,b),L in zip(B,key):
                    for k in L:
                        path=[a,*range(t,t+k),b]
                        edges.extend(zip(path,path[1:])); t+=k
                yield n+4,edges
            if n==8:continue
            for i,(a,b) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((a,n),(n,b),(n,n+1),(n+1,n+1)))
                add(R+((a,n),(n,n+1),(n,n+1),(n+1,b)))
                for j in range(i+1,len(E)):
                    c,d=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)))
        layer=new

def pats(s=()):
    if len(s)==8:
        yield s;return
    for a in range(min(4,max(s,default=-1)+2)):
        if len(s)<4 or a!=s[len(s)-4]:yield from pats(s+(a,))
def canon(s):
    d={};return tuple(d.setdefault(x,len(d)) for x in s)
def line(x):return ' '.join(map(str,x))
def run(cpp,inp,binary=False):
    with tempfile.TemporaryDirectory() as d:
        w=Path(d);(w/'x.cpp').write_text(cpp)
        subprocess.run(['g++','-O3','-march=native','-std=c++17',str(w/'x.cpp'),'-o',str(w/'x')],check=True)
        return subprocess.run([str(w/'x')],input=('\n'.join(inp)+'\n').encode(),
                              stdout=subprocess.PIPE if binary else None,check=True).stdout
P=list(pats()); ix={p:i for i,p in enumerate(P)}; ports=list(I.permutations(range(4)))
perm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in ports])
F=list(fragments())
T=np.frombuffer(run(r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
using namespace std;
int raw[65536],can[65536],g[12][3],deg[12],n,np,col[12];unsigned char tab[868];
unsigned seen[1<<24],stamp;
void dfs(int i,int used){
 if(i==n){
  int own=0,m[4];
  for(int j=0;j<4;j++){int v=n-4+j,a=col[g[v][0]],b=col[g[v][1]];own=4*own+col[v];
   m[j]=a==b?15^(1<<a)^(1<<col[v]):(1<<a)|(1<<b);}
  unsigned k=own;for(int a:m)k=(k<<4)|a;
  if(seen[k]==stamp)return;seen[k]=stamp;
  for(int a=m[0];a;a&=a-1)for(int b=m[1];b;b&=b-1)
   for(int c=m[2];c;c&=c-1)for(int d=m[3];d;d&=d-1)
    tab[raw[(((own*4+__builtin_ctz(a))*4+__builtin_ctz(b))*4+__builtin_ctz(c))*4+__builtin_ctz(d)]]=1;
  return;
 }
 int m=(1<<min(4,used+1))-1;
 for(int k=0;k<deg[i];k++){
  int u=g[i][k];if(u<i)m&=~(1<<col[u]);
  if(deg[u]==3){int a=-1,b=-1;for(int h=0;h<3;h++)if(g[u][h]<i){b=a;a=col[g[u][h]];}
   if(b!=-1)m&=a==b?~(1<<a):(1<<a)|(1<<b);}
 }
 while(m){int a=__builtin_ctz(m);m&=m-1;col[i]=a;dfs(i+1,max(used,a+1));}
}
int main(){
 assert(scanf("%d",&np)==1 && np==868);
 for(int j=0;j<np;j++){int k=0,a;for(int i=0;i<8;i++){assert(scanf("%d",&a)==1);k=4*k+a;}can[k]=j;}
 for(int k=0;k<65536;k++){int h=0,m[4]={-1,-1,-1,-1},s=0;
  for(int j=14;j>=0;j-=2){int a=(k>>j)&3;if(m[a]<0)m[a]=s++;h=4*h+m[a];}raw[k]=can[h];}
 int nf;assert(scanf("%d",&nf)==1);
 while(nf--){int ne;assert(scanf("%d%d",&n,&ne)==2);fill(deg,deg+n,0);
  while(ne--){int a,b;assert(scanf("%d%d",&a,&b)==2);g[a][deg[a]++]=b;g[b][deg[b]++]=a;}
  stamp++;fill(tab,tab+np,0);dfs(0,0);fwrite(tab,1,np,stdout);}
}
''',[str(len(P)),*map(line,P),str(len(F)),*(line([n,len(E),*(a for e in E for a in e)]) for n,E in F)],True),
np.uint8).reshape(len(F),len(P))
def bits(row):return int.from_bytes(np.packbits(row,bitorder='little'),'little')
minimum=[]; seen=set(); origin=[]
for i in np.argsort(T.sum(1),kind='stable'):
    if not T[i].any():continue
    orbit={bits(r):j for j,r in enumerate(T[i][perm])};r=next(iter(orbit))
    if r in seen:continue
    seen.update(orbit)
    if not any((m&r)==m for m in minimum):
        minimum.extend(orbit);origin.extend((i,ports[j]) for j in orbit.values())
V=np.unpackbits(np.frombuffer(b''.join(m.to_bytes(109,'little') for m in minimum),np.uint8).reshape(-1,109),
                axis=1,bitorder='little')[:,:868]
assert len(V)==6384
nodes=[]
def tree(sel):
    h=len(nodes); meet=V[sel].all(0); ids=np.flatnonzero(meet); children=[]
    nodes.append((len(sel),ids,children))
    if len(sel)==1:return h
    target=next(k for k in (8,22,50,100,190,340,560,869) if k>len(ids))
    rem=sel
    while len(rem):
        sub=rem
        while len(sub)>1:
            count=V[sub].sum(0); fixed=count==len(sub)
            if np.count_nonzero(fixed)>=target:break
            count[fixed]=0;p=count.argmax();assert count[p]
            sub=sub[V[sub,p]!=0]
        children.append(tree(sub))
        rem=np.setdiff1d(rem,sub,assume_unique=True)
    return h
tree(np.arange(len(V)))
pairs=list(I.permutations(range(4),2)); inv=[pairs.index(e[::-1]) for e in pairs]
def word(p,f):return tuple(pairs.index((f[p[i]],f[p[4+i]])) for i in range(4))
di={word(p,f):j for j,p in enumerate(P) for f in ports}
words=[di[r] for r in I.product(range(12),repeat=4)]
norm=[sum(a*12**(3-i) for i,a in enumerate(word(p,range(4)))) for p in P]
inp=[line(words),line(norm),line(inv),str(len(nodes))]
for w,ids,ch in nodes:inp.append(line([w,len(ids),len(ch),*ids,*ch]))
print("triangle common-table separator: tree nodes",len(nodes),"root classes",len(nodes[0][2]),flush=True)
run(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <numeric>
#include <vector>
using namespace std;
using U=unsigned long long;using Ar=array<int,3>;
struct B{
 U a[14]={};
 void set(int p){a[p/64]|=1ull<<(p%64);}
 bool hit(const B& o)const{for(int j=0;j<14;j++)if(a[j]&o.a[j])return true;return false;}
 void add(const B&o){for(int j=0;j<14;j++)a[j]|=o.a[j];}
};
struct Node{int wt;vector<int> p,ch;B m;};
vector<Node> N;
int id[20736],norma[868],inv[12];vector<int> lit[868];
struct Projection{vector<int> a;vector<unsigned short>b[12],c[144];};
B R[868];int misses[2];
int avoid(int h,const B &reach){
 if(N[h].m.hit(reach))return -1;
 if(N[h].ch.empty())return h;
 for(int c:N[h].ch){int k=avoid(c,reach);if(k>=0)return k;}
 return -1;
}
bool rectangle(int h){
 B reach;
 for(int j:N[h].p)reach.add(R[j]);
 int k=avoid(0,reach);
 if(k<0)return true;
 if(N[h].ch.empty()){misses[0]=h;misses[1]=k;return false;}
 // A right leaf missed by the common table may already witness failure
 // against a specific left leaf; test this before descending on the left.
 B possible;
 for(int j=0;j<868;j++)if(R[j].hit(N[k].m))possible.set(j);
 int u=avoid(h,possible);
 if(u>=0){misses[0]=u;misses[1]=k;return false;}
 for(int c:N[h].ch)if(!rectangle(c))return false;
 return true;
}
void proj(Projection &t,int h,int role,int cap){
 auto &p=N[h].p;int n=p.size(),l=min(n,cap);
 for(int i=0;i<l;i++){
  int j=p[i*n/l];
  if(role==0){t.a.push_back(norma[j]);continue;}
  for(int r:lit[j]){
   if(role==1)t.b[r/144%12].push_back(r);
   else t.c[r/144].push_back(r);
  }
 }
}
bool certify(Ar t,int cap){
 Projection A,B0,C;proj(A,t[0],0,cap);proj(B0,t[1],1,cap);proj(C,t[2],2,cap);
 memset(R,0,sizeof(R));
 for(int a:A.a){
  int ab=inv[a/1728],ac=inv[a/144%12],ad=inv[a/12%12],ae=inv[a%12];
  for(int b:B0.b[ab]){
   int bc=inv[b/1728],bd=inv[b/12%12],be=inv[b%12];
   int d=(144*ad+12*bd)*12,e=(144*ae+12*be)*12;
   for(int c:C.c[12*ac+bc]){
    int rd=d+12*inv[c/12%12],re=e+12*inv[c%12];
    for(int j=0;j<12;j++)R[id[rd+j]].set(id[re+inv[j]]);
   }
  }
 }
 return rectangle(0);
}
U queries=0,coarse=0,coarsebad=0,vol=0,passes=0,fail=0;
bool stopped=false;chrono::steady_clock::time_point startt;
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-startt).count();}
void account(Ar t,int orbit){
 U w=orbit;for(int h:t)w*=N[h].wt;vol+=w;++passes;
}
void refine(Ar t,int orbit){
 if(stopped)return;
 if(elapsed()>167){stopped=true;return;}
 queries++;
 if(certify(t,64)){account(t,orbit);return;}
 int k=-1;for(int j=0;j<3;j++)
  if(!N[t[j]].ch.empty() && (k<0||N[t[j]].p.size()<N[t[k]].p.size()))k=j;
 if(k<0){
  if(certify(t,868)){account(t,orbit);return;}
  printf("INCOMPATIBLE exact five leaves %d %d %d %d %d\n",t[0],t[1],t[2],misses[0],misses[1]);
  fflush(stdout);fail++;stopped=true;return;
 }
 for(int z:N[t[k]].ch){Ar s=t;s[k]=z;refine(s,orbit);if(stopped)return;}
}
int main(){
 for(int &x:id)assert(scanf("%d",&x)==1);for(int &x:norma)assert(scanf("%d",&x)==1);
 for(int &x:inv)assert(scanf("%d",&x)==1);
 for(int r=0;r<20736;r++)lit[id[r]].push_back(r);
 int nn;assert(scanf("%d",&nn)==1);N.resize(nn);
 for(auto &t:N){int n,k;assert(scanf("%d%d%d",&t.wt,&n,&k)==3);t.p.resize(n);t.ch.resize(k);
  for(int &j:t.p){assert(scanf("%d",&j)==1);t.m.set(j);}for(int &j:t.ch)assert(scanf("%d",&j)==1);}
 startt=chrono::steady_clock::now();vector<pair<Ar,int>> bad;
 for(int a:N[0].ch)for(int b:N[0].ch)for(int c:N[0].ch){
  Ar t={a,b,c};if(Ar{b,c,a}<t||Ar{c,a,b}<t)continue;
  int orbit=a==b&&b==c?1:3;coarse++;queries++;
  if(certify(t,64))account(t,orbit);else{bad.push_back({t,orbit});coarsebad++;}
 }
 printf("coarse triples %llu inconclusive %llu certified ordered first-three tuples %llu seconds %.2f\n",
 coarse,coarsebad,vol,elapsed());fflush(stdout);
 for(auto [t,o]:bad){refine(t,o);if(stopped)break;}
 printf("queries %llu certified boxes %llu certified ordered first-three tuples %llu / 260182831104; exact failures %llu completed %d seconds %.2f\n",
 queries,passes,vol,fail,!stopped,elapsed());fflush(stdout);
}
''',inp)
```
