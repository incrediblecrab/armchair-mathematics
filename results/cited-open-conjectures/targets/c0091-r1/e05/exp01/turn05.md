```python
import itertools as I, subprocess, tempfile
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

def fragments():
    yield 4, [(0,1),(1,2),(2,3),(3,0)]
    layer=[((0,1),)*3, ((0,0),(0,1),(1,1))]
    for n in (2,4,6,8):
        new=[]; buckets=defaultdict(list)
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=str(m))
            k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if any(nx.is_isomorphic(G,H,edge_match=lambda a,b:a['m']==b['m']) for H in buckets[k]): return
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
                if key in seen or any((a==b and min(L)<2) or L.count(0)>1
                                      for (a,b),L in zip(B,key)): continue
                seen.update(tuple(key[i] for i in p) for p in perms)
                edges=[]; t=n
                for (a,b),L in zip(B,key):
                    for k in L:
                        path=[a,*range(t,t+k),b]
                        edges.extend(zip(path,path[1:])); t+=k
                yield n+4,edges
            if n==8: continue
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
        yield s; return
    for a in range(min(4,max(s,default=-1)+2)):
        if len(s)<4 or a!=s[len(s)-4]: yield from pats(s+(a,))
P=list(pats()); F=list(fragments()); W=tempfile.TemporaryDirectory(); w=Path(W.name)
def compile_run(name,cpp,inp,binary=False):
    (w/(name+'.cpp')).write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',str(w/(name+'.cpp')),'-o',str(w/name)],check=True)
    return subprocess.run([str(w/name)],input=('\n'.join(inp)+'\n').encode(),
                          stdout=subprocess.PIPE if binary else None,check=True).stdout

def line(x): return ' '.join(map(str,x))
inp=[str(len(P)),*map(line,P),str(len(F)),*(line([n,len(E),*(a for e in E for a in e)]) for n,E in F)]
cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>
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
'''
T=np.frombuffer(compile_run("local",cpp,inp,True),np.uint8).reshape(len(F),len(P))
def canon(t):
    d={};return tuple(d.setdefault(x,len(d)) for x in t)
ix={p:i for i,p in enumerate(P)}; ports=list(I.permutations(range(4)))
perm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in ports])
minimum=[]; origin=[]; distinct=set()
for i in np.argsort(T.sum(1),kind='stable'):
    if not T[i].any(): continue
    orb={int.from_bytes(b,'little'):j for j,b in enumerate(np.packbits(T[i][perm],axis=1,bitorder='little'))}
    r=next(iter(orb))
    if r in distinct: continue
    distinct.update(orb)
    if any((m&r)==m for m in minimum): continue
    minimum.extend(orb); origin.extend((i,ports[j]) for j in orb.values())
assert len(minimum)==6384 and len(distinct)==31936
V=np.unpackbits(np.frombuffer(b''.join(m.to_bytes(109,'little') for m in minimum),np.uint8).reshape(-1,109),
                axis=1,bitorder='little')[:,:len(P)].copy()
# Node certificate = intersection of its tables. Refine only inconclusive boxes.
nodes=[]; leaves={}
def tree(sel,level=0):
    h=len(nodes); meet=np.all(V[sel],axis=0); nodes.append([len(sel),np.flatnonzero(meet),[]])
    if len(sel)==1:
        leaves[h]=int(sel[0]);return h
    targets=(8,22,50,100,190,340,560,869)
    while targets[level]<=meet.sum(): level+=1
    rem=sel
    while len(rem):
        sub=rem
        while len(sub)>1:
            cnt=V[sub].sum(0); eq=(cnt==len(sub))
            if eq.sum()>=targets[level]: break
            cnt[eq]=0;j=cnt.argmax();assert cnt[j]>0
            sub=sub[V[sub,j]!=0]
        nodes[h][2].append(tree(sub,level))
        rem=np.setdiff1d(rem,sub,assume_unique=True)
    return h
tree(np.arange(len(V)))
print("minimal rows",len(V),"tree nodes",len(nodes),"root children",
      [(nodes[z][0],len(nodes[z][1])) for z in nodes[0][2]],flush=True)
inp=[line([len(P),len(nodes)]),*map(line,P)]
for wt,p,ch in nodes: inp.append(line([wt,len(p),len(ch),*p,*ch]))
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned long long;
struct Bits{U a[14]={}; void set(int p){a[p/64]|=1ull<<(p%64);} bool has(int p)const{return (a[p/64]>>(p%64))&1;}};
struct Node{int wt,k;Bits m;vector<int> child;};
vector<Node> N;
int pw[5]={1,12,144,1728,20736},rev[12],id[5][20736],normrow[868];
struct Ext{unsigned short a[2];int n=0;}; vector<Ext> ext[4];
vector<Bits> allow[5][4];
int code(int a,int b){return 3*a+b-(a<b);}
bool fits(int v,int d,int pref,const Bits &x){
 if(d==4)return x.has(id[v][pref]);
 const Bits &a=allow[v][d][pref];
 for(int j=0;j<14;j++)if(a.a[j]&x.a[j])return true;
 return false;
}
using Arr=array<int,5>;
bool join(int v,const Arr &box,const Arr &pre){
 if(v==4)return true; // Previous look-ahead checked its full row.
 auto &m=N[box[v]].m;auto &a=allow[v][v][pre[v]];
 for(int j=0;j<14;j++)for(U s=m.a[j]&a.a[j];s;s&=s-1){
  int p=64*j+__builtin_ctzll(s);
  int L=v?ext[v][pre[v]*868+p].n:1;
  for(int l=0;l<L;l++){
   int r=v?ext[v][pre[v]*868+p].a[l]:normrow[p];Arr next=pre;bool ok=true;
   for(int u=4;u>v;u--){next[u]=12*pre[u]+rev[r%12];r/=12;
    if(!fits(u,v+1,next[u],N[box[u]].m)){ok=false;break;}}
   if(ok&&join(v+1,box,next))return true;
  }
 }
 return false;
}
U checks=0,passed=0,volume=0,fail=0;bool stop=false;
chrono::steady_clock::time_point startt;
void cover(Arr b,int orbit){
 if(stop)return;
 if((++checks%65536)==0){
  double dt=chrono::duration<double>(chrono::steady_clock::now()-startt).count();
  if(dt>158){stop=true;return;}
 }
 if(join(0,b,{})){
  U w=orbit;for(int i:b)w*=N[i].wt;volume+=w;++passed;return;
 }
 int k=-1;for(int i=0;i<5;i++)if(!N[b[i]].child.empty() && (k<0||N[b[i]].k<N[b[k]].k))k=i;
 if(k<0){
  printf("INCOMPATIBLE LEAVES");for(int a:b)printf(" %d",a);puts("");fflush(stdout);
  fail++;if(fail==8)stop=true;return;
 }
 int h=b[k];for(int c:N[h].child){b[k]=c;cover(b,orbit);if(stop)return;}
}
U roots=0;
void visit(int v,Arr b){
 if(stop)return;
 if(v!=5){for(int c:N[0].child){b[v]=c;visit(v+1,b);if(stop)return;}return;}
 int orbit=1;
 for(int i=1;i<5;i++){auto z=b;rotate(z.begin(),z.begin()+i,z.end());if(z<b)return;if(z!=b)orbit=5;}
 roots++;cover(b,orbit);
}
int main(){
 int np,nn;assert(scanf("%d%d",&np,&nn)==2);N.resize(nn);
 for(int v=0;v<5;v++)for(int d=0;d<=min(v,3);d++)allow[v][d].resize(pw[d]);
 for(int v=1;v<4;v++)ext[v].resize(pw[v]*868);
 for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)rev[code(a,b)]=code(b,a);
 for(int p=0;p<np;p++){
  int u[8];for(int &x:u)assert(scanf("%d",&x)==1);int used=1+*max_element(u,u+8);
  array<int,4> f={0,1,2,3};
  do{if(!is_sorted(f.begin()+used,f.end()))continue;
   for(int v=0;v<5;v++){int r=0;
    for(int j=0;j<5;j++)if(j!=v){int z=(j-v+5)%5-1;r=12*r+code(f[u[z]],f[u[4+z]]);}
    id[v][r]=p;
    for(int d=0;d<=min(3,v);d++)allow[v][d][r/pw[4-d]].set(p);
    if(v==0&&is_sorted(f.begin(),f.end()))normrow[p]=r;
    if(v>0&&v<4){auto &e=ext[v][(r/pw[4-v])*868+p];assert(e.n<2);e.a[e.n++]=r;}
   }
  }while(next_permutation(f.begin(),f.end()));
 }
 for(auto &t:N){int nc;assert(scanf("%d%d%d",&t.wt,&t.k,&nc)==3);
  for(int j=0,p;j<t.k;j++){assert(scanf("%d",&p)==1);t.m.set(p);}
  t.child.resize(nc);for(int &c:t.child)assert(scanf("%d",&c)==1);
 }
 startt=chrono::steady_clock::now();visit(0,{});
 printf("root necklaces %llu boxes %llu certified boxes %llu certified labelled minimal tuples %llu incompatible %llu completed %d\n",
 roots,checks,passed,volume,fail,!stop);
}
'''
out=compile_run("boxes",cpp,inp,True).decode()
print(out,flush=True)
for l in out.splitlines():
    if l.startswith('INCOMPATIBLE'):
        obj=[]
        for h in map(int,l.split()[2:]):
            i,r=origin[leaves[h]];n,E=F[i]; g=nx.Graph();g.add_nodes_from(range(n));g.add_edges_from(E)
            obj.append((nx.to_graph6_bytes(g,header=False).decode().strip(),r))
        print("rebuild: native port j joins cyclic neighbour offset 1+r[j]",obj)
print("target volume",len(V)**5)
```
