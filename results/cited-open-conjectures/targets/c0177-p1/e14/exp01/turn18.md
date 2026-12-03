```python
from itertools import permutations, combinations
from pathlib import Path
from collections import Counter
import base64, zlib, tempfile, subprocess
import networkx as nx
from pysat.solvers import Glucose3

# Keep the interface between differently oriented blocks unrestricted.
# Put the low cuts INSIDE a run, where a Cartesian-product relation
# makes the choices at the two ends independent.
blob=r"""c-mEz+iu%142JLhQk14Dl;gBYkb3G?WK3aW@s<D%3bb}x?A=GoC*{WAXCC!a_FYqDtH-OxY;~ZVpU)-R?%W=cwwbH1;7psjui()ze|Z<*|3egB|9x@f6(CZ!ZmKt!>=TuWDhmPR{TCPoIq>_>iu1;p&k6!gHeoy2AC;rYey!Fp**%YBltHQ4*WOQcx_Ud$(A7`U3rXzihlA0+G;{o>u?|;YL9=r!xW(@bKm*?UumbQSep<i+0pX~i%{KiCf(f(tVlmv&f(Jlj6EEdv$!+f8^po4njes6Nd*m^WgZCjF15O9vTvA?T8^`#IQ%7uA**9QGD^L+ha1LgCUxHoq`T}6gb@-Z$!T3Ars}bHsGo{q1)lFsbl7`9;UQjDA6ci4KO}PY%8ikHHD2YK<kRW_ZbVi>@$Fc`gET}P+{X<H%Grrz#p)Y;fNHA%{m^SK5ZnU4Vlia0pZ+*DK8L#Y38a<UaSEaWa&Zu!*C?lSdn-jeeMJw?}B&F4W#WrpsqGoSckT2my-y-X5jv#m`DLt=Xa$d&tyq6uNN}eURy^%enD}%5%DSC8@42(;G@a&f(lyFLN1(RIC0vFtIFz0&m6DFm)63DlT5S&QYNp3q|(T;-)GT15@R>q}>b6=v)9gncV0$T00=gOYHBV%Ui{PbBJEimrquS`W@@sD4Q&@t{QqG9iq@o@-7k=^Dl2|nwb`&-ySD`Q-&%M&l7p48yGQCpQiQaq9Lt@&rPCFH%e<4@*f_#(w0)PH@0n?V"""
caps=[nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(blob)).splitlines()]
P=list(permutations(range(5)))
def canon(w):
    return min(tuple(tuple(sorted((p[i],p[j]))) for i,j in w) for p in P)
words=sorted({canon(w) for es in (((0,1),(1,2),(2,3),(3,4),(0,4)),
                                  ((0,1),(0,1),(2,3),(2,4),(3,4)))
              for w in set(permutations(es))})
def block(w):
    g=nx.Graph();rr=[[] for _ in range(5)]
    for j,(a,b) in enumerate(w):
        g.add_edge(2*j,2*j+1)
        for i,v in ((a,2*j),(b,2*j+1)):
            if rr[i]:g.add_edge(rr[i][-1],v)
            rr[i].append(v)
    return g,[r[0] for r in rr],[r[-1] for r in rr]
def rectangular_core(w):
    g,f,e=block(w);cs=[]
    for i in g:
        vs=[4*i+c+1 for c in range(4)]
        cs.append(vs);cs.extend([-a,-b] for a,b in combinations(vs,2))
        for j,d in nx.single_source_shortest_path_length(g,i,cutoff=3).items():
            if j<i:cs.extend([-4*i-c-1,-4*j-c-1] for c,k in enumerate((1,1,2,3)) if d<=k)
    for i in e:
        for j in (i,*g[i]):cs.append([-(4*j+4)])
    rows=[0]*32
    with Glucose3(bootstrap_with=cs) as s:
        for a in range(16):
            aa=[4*v+1+(1^(a>>i&1)) for i,v in enumerate(f)]
            for b in range(32):
                if s.solve(assumptions=aa+[4*v+1+(b>>i&1) for i,v in enumerate(e)]):
                    rows[a]|=1<<b;rows[31^a]|=1<<(31^b)
    vals={v for v in rows if v}
    assert len(vals)==1
    return sum(1<<a for a,r in enumerate(rows) if r),vals.pop()

def record(g,ports,ends=(),allowed=0,clear=0):
    return " ".join(map(str,[len(g),g.number_of_edges(),*(x for e in g.edges() for x in e),
                             *ports,len(ends),*ends,allowed,clear]))+"\n"
data="".join(record(g,[v for v in g if g.degree(v)==2]) for g in caps)
types=[]
for w in words:
    rect=[rectangular_core(w*i) for i in range(3,8)]
    assert len(set(rect))==1
    dom,ran=rect[0]
    types.append((dom.bit_count(),ran.bit_count()))
    g,f,e=block(w)
    data+=record(g,f,e,dom,1)
    data+=record(g,e,f,sum(1<<(31^b) for b in range(32) if ran>>b&1),0)
print("Core rectangles for repetitions 3..7:",len(words)*5,
      "sizes (input,output), by round:",dict(sorted(Counter(types).items())),flush=True)
cpp=r'''
#include <bits/stdc++.h>
using namespace std;
using W=uint64_t;
const int P=18,K=1889568,pw[]={1,18,324,5832,104976},rad[]={1,1,2,3};
int A[P],B[P],D[P],id[4][4][2],seen[K],ep,lo[120][5832],hi[120][324];
vector<int> mate[P],profiles[148];
static W accepts[148][(K+63)/64];
void init(){
 int z=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)for(int d=(a==3||b==3);d<=1;d++)
 {A[z]=a;B[z]=b;D[z]=d;id[a][b][d]=z++;}
 for(int u=0;u<P;u++)for(int v=0;v<P;v++)if(A[u]==B[v]&&B[u]==A[v]&&D[u]+D[v]-(A[u]==3)-(B[u]==3)<=1)mate[u].push_back(v);
 array<int,5> p={0,1,2,3,4};int k=0;
 do{
  for(int s=0;s<5832;s++)lo[k][s]=s%18*pw[p[0]]+(s/18%18)*pw[p[1]]+s/324*pw[p[2]];
  for(int s=0;s<324;s++)hi[k][s]=s%18*pw[p[3]]+s/18*pw[p[4]];k++;
 }while(next_permutation(p.begin(),p.end()));
}
struct Gen{
 int n,nb[24]{},p[5],e[5],ne,ds[24][24]{},ord[24]{},near[24][4]{},used[4]{},col[24]{},lim[24]{},forbid=0;
 uint32_t allowed;
 vector<int> out;
 void dfs(int i){
  if(i==n+5){
   if(ne){int m=0;for(int j=0;j<5;j++)m|=col[e[j]]<<j;if(!(allowed>>m&1))return;}
   int h=0;for(int j=0;j<5;j++)h+=pw[j]*id[col[p[j]]][col[n+j]][!!(used[3]&(nb[p[j]]|1<<p[j]))];
   if(seen[h]!=ep){seen[h]=ep;out.push_back(h);}return;
  }
  int x=ord[i];for(int c=0;c<lim[x];c++)if(!(used[c]&near[x][c])&&!(c==3&&(forbid>>x&1))){
   col[x]=c;used[c]^=1<<x;dfs(i+1);used[c]^=1<<x;
  }
 }
 vector<int> read(){
  int m;cin>>n>>m;while(m--){int a,b;cin>>a>>b;nb[a]|=1<<b;nb[b]|=1<<a;}
  for(int j=0;j<5;j++){cin>>p[j];nb[p[j]]|=1<<(n+j);nb[n+j]=1<<p[j];}
  cin>>ne;for(int j=0;j<ne;j++)cin>>e[j];int clear;cin>>allowed>>clear;
  int N=n+5;fill(lim,lim+N,4);
  for(int j=0;j<ne;j++){lim[e[j]]=2;if(clear)forbid|=(1<<e[j])|nb[e[j]];}
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)ds[i][j]=(i==j?0:(nb[i]>>j&1)?1:99);
  for(int k=0;k<N;k++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
  int vis=0;for(int i=0;i<N;i++){
   int best=-1,score=-1;for(int j=0;j<N;j++)if(!(vis>>j&1)){
    int s=0;for(int k=0;k<N;k++)if(vis>>k&1)s+=ds[j][k]==1?100:ds[j][k]==2?30:ds[j][k]==3?7:0;
    s=s*4+__builtin_popcount((unsigned)nb[j])+(lim[j]==2?55:0);if(s>score){best=j;score=s;}}
   ord[i]=best;vis|=1<<best;for(int c=0;c<4;c++)for(int j=0;j<N;j++)if(ds[best][j]<=rad[c])near[best][c]|=1<<j;}
  ++ep;dfs(0);mt19937 rng(801);shuffle(out.begin(),out.end(),rng);return move(out);
 }
};
void matches(int c,int s,int i,int h){
 if(i==5){accepts[c][h>>6]|=W(1)<<(h&63);return;}
 for(int t:mate[s%18])matches(c,s/18,i+1,h+pw[i]*t);
}
int misses(int s,int t){
 int n=0;
 for(int p=0;p<120;p++){
  bool ok=false;for(int x:profiles[s]){
   int h=lo[p][x%5832]+hi[p][x/5832];if(accepts[t][h>>6]>>(h&63)&1){ok=true;break;}
  }
  n+=!ok;
 }
 return n;
}
int main(){
 init();for(int i=0;i<148;i++){profiles[i]=Gen().read();for(int s:profiles[i])matches(i,s,0,0);}
 assert(profiles[0].size()==1840);
 int left=0,right=0,join=0;vector<int> lc(22),rc(22);int adj[22][22]{};
 for(int h=0;h<22;h++)for(int c=0;c<104;c++){
  lc[h]+=misses(104+2*h,c);rc[h]+=misses(105+2*h,c);
 }
 for(int h=0;h<22;h++)for(int j=0;j<22;j++)adj[h][j]=misses(105+2*h,104+2*j);
 for(int h=0;h<22;h++){
  left+=lc[h];right+=rc[h];int n=accumulate(adj[h],adj[h]+22,0);join+=n;
  cout<<"round "<<h<<" fringe profile sizes "<<profiles[104+2*h].size()<<","<<profiles[105+2*h].size()
      <<" missing cap joins "<<lc[h]<<","<<rc[h]<<" missing outgoing block joins "<<n<<"\n";
 }
 cout<<"CAP->BLOCK "<<left<<"/"<<104*22*120<<" missing; BLOCK->CAP "<<right<<"/"<<104*22*120
     <<" missing; BLOCK->BLOCK "<<join<<"/"<<22*22*120<<" missing.\n";
 if(join)for(int i=0;i<22;i++)for(int j=0;j<22;j++)if(adj[i][j])cout<<"absent bridge type "<<i<<" "<<j<<" "<<adj[i][j]<<"\n";
}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"c.cpp";e=Path(t)/"c";s.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=data,text=True,check=True)
```
