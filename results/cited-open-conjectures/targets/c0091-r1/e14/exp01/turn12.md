```python
from pathlib import Path
import tempfile, subprocess, base64, zlib, itertools, collections
from pysat.solvers import Solver

gen=zlib.decompress(base64.b64decode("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")).decode()

# View cache cleanliness as a testable invariant: every accepted intrinsic
# box comes from a legal internal colouring of this very shore.
search=r'''
using W=uint64_t;using A=array<int,5>; const int T=248832,N=10376,L=(N+63)/64;using Bits=array<W,L>;
int rep[N],id[T],nr;unsigned short perm[N][120];A perms[120];Bits compatible[N];
int pc(int z){return __builtin_popcount(z);}int lb(int z){return __builtin_ctz(z);}
int code(int x,int y){assert(x!=y);return 3*x+y-(x<y);}
int other(int d){return d%3+(d%3>=d/3);}
A decode(int h){A a{};for(int i=4;i>=0;i--)a[i]=h%12,h/=12;return a;}
void init(){
 fill_n(id,T,-1);A a{0,1,2,3,4};int ix=0;do{perms[ix++]=a;}while(next_permutation(a.begin(),a.end()));
 for(int h=0;h<T;h++)if(id[h]<0){auto z=decode(h);int b=nr++;rep[b]=h;array<int,4> p{0,1,2,3};
  do{int y=0;for(int d:z)y=12*y+code(p[d/3],p[other(d)]);id[y]=b;}while(next_permutation(p.begin(),p.end()));}
 assert(nr==N);for(int b=0;b<N;b++){auto z=decode(rep[b]);for(int p=0;p<120;p++){int y=0;for(int i:perms[p])y=y*12+z[i];perm[b][p]=id[y];}
  int allowed[5][4];for(int i=0;i<5;i++){int j=0,x=z[i]/3,f=other(z[i]);for(int y=0;y<4;y++)if(y!=x&&y!=f)
   for(int e=0;e<4;e++)if(e!=x&&e!=y)allowed[i][j++]=code(y,e);assert(j==4);}
  for(int i:allowed[0])for(int j:allowed[1])for(int k:allowed[2])for(int l:allowed[3])for(int m:allowed[4]){
   int h=id[(((12*i+j)*12+k)*12+l)*12+m];compatible[b][h/64]|=W(1)<<(h%64);}
 }
}
struct Search{
 int n,k,g[17]{},c[17]{},o[17],na[17]{},nt[17]{},a[17][3],t[17][3][2],ports[5][2];
 Search(const Part&q):n(q.k+5),k(q.k){
  for(auto [x,y]:q.g){assert(x!=y&&!(g[x]>>y&1));g[x]|=1<<y;g[y]|=1<<x;}
  for(int i=0;i<n;i++)assert(pc(g[i])==(i<k?3:2));
  for(int i=k;i<n;i++){int z=g[i];ports[i-k][0]=lb(z);ports[i-k][1]=lb(z&(z-1));}
  int used=0;for(int j=0;j<n;j++){int hi=-1;
   for(int v=0;v<n;v++)if(!(used>>v&1)){int s=100*pc(g[v]&used)+pc(g[v]);for(int z=g[v]&((1<<k)-1);z;z&=z-1){int d=pc(g[lb(z)]&used);s+=d==2?310:d==1?23:0;}if(s>hi)hi=s,o[j]=v;}
   int v=o[j];for(int z=g[v]&used;z;z&=z-1)a[j][na[j]++]=lb(z);
   for(int z=g[v]&((1<<k)-1);z;z&=z-1){int h=g[lb(z)]&used;if(pc(h)==2){int i=nt[j]++;t[j][i][0]=lb(h);t[j][i][1]=lb(h&(h-1));}}
   used|=1<<v;}
 }
 template<class F>bool dfs(int j,int used,F&f){if(j==n){
  int h=0;for(int i=0;i<5;i++){int x=c[k+i],u=c[ports[i][0]],v=c[ports[i][1]];int e=u==v?u:15^x^u^v;h=12*h+code(lb(x),lb(e));}return f(id[h]);}
  int m=(1<<min(4,used+1))-1;for(int i=0;i<na[j];i++)m&=~c[a[j][i]];
  for(int i=0;i<nt[j];i++){int x=c[t[j][i][0]],y=c[t[j][i][1]];m&=(x==y?~x:x|y);}
  for(;m;m&=m-1){int v=m&-m;c[o[j]]=v;if(dfs(j+1,max(used,lb(v)+1),f))return true;}return false;}
};
'''
driver=r'''
#include <set>
#include <ctime>
struct C{Part q;Bits bad;int n;};vector<C> caps;
int stamp,seen[N],stride;vector<W> row,buf;V active;vector<V> groups;
long long countB[2]{},emptyB[2]{},res[2]{},badJoin[2]{},noSmall,uniSmall;
struct Save{long long freq[2]{};long long nf;};map<V,Save> saved;
time_t start;
bool isS(Search&s){if(s.k!=4)return false;set<int> pairs;for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(s.g[i]>>j&1)pairs.insert((1<<i)|(1<<j));
 for(int i=4;i<9;i++){if(s.g[i]>>4)return false;pairs.insert(s.g[i]);}return pairs.size()==6;}
void kernel(){
 sort(caps.begin(),caps.end(),[](auto&a,auto&b){return a.n>b.n;});
 using Al=vector<array<W,2>>;vector<Al> maxs;int freq[N]{};
 for(int ix=0;ix<(int)caps.size();ix++){
  auto &e=caps[ix];V bad;for(int w=0;w<L;w++)for(W v=e.bad[w];v;v&=v-1)bad.push_back(64*w+__builtin_ctzll(v));
  sort(bad.begin(),bad.end(),[&](int a,int b){return freq[a]<freq[b];});
  int choice=-1;for(int j=0;j<(int)maxs.size();j++){auto&m=maxs[j];W lo=~W(0),hi=(W(1)<<56)-1;for(int b:bad){lo&=m[b][0];hi&=m[b][1];if(!(lo|hi))break;}
   if(lo|hi){choice=j;break;}}
  if(choice<0){
   choice=maxs.size();Al m(N);for(int b:bad)for(int p=0;p<120;p++){int v=perm[b][p];m[v][p/64]|=W(1)<<(p%64);}
   for(int b=0;b<N;b++)freq[b]+=__builtin_popcountll(m[b][0])+__builtin_popcountll(m[b][1]);maxs.push_back(move(m));groups.emplace_back();
  }
  groups[choice].push_back(ix);
 }
 stride=2*maxs.size();row.resize(N*stride);for(int b=0;b<N;b++)for(int j=0;j<(int)maxs.size();j++)for(int s=0;s<2;s++)row[b*stride+2*j+s]=maxs[j][b][s];
 buf.resize(stride);active.resize(stride);
 printf("small: empty %lld universal %lld other %zu maxima %zu\n",noSmall,uniSmall,caps.size(),maxs.size());fflush(stdout);
}
void stats(){printf("time %ld B conn/disc %lld/%lld empty %lld/%lld residual %lld/%lld residual signatures %zu bad joins %lld/%lld\n",(long)(time(0)-start),countB[1],countB[0],emptyB[1],emptyB[0],res[1],res[0],saved.size(),badJoin[1],badJoin[0]);fflush(stdout);}
void process(const Part&q,bool connected){
 if(q.k<12&&!connected)return;
 Search s(q);++stamp;
 if(q.k<12){
  if(isS(s))return;Bits bad;bad.fill(~W(0));bad.back()=(W(1)<<(N%64))-1;int act_[L],na=L;iota(act_,act_+L,0);bool found=false;
  auto accept=[&](int b){found=true;if(seen[b]==stamp)return false;seen[b]=stamp;
   for(int i=0;i<na;){int w=act_[i];if((bad[w]&=~compatible[b][w]))i++;else act_[i]=act_[--na];}return !na;};
  s.dfs(0,0,accept);if(!found){noSmall++;return;}if(!na){uniSmall++;return;}
  int sz=0;for(W w:bad)sz+=__builtin_popcountll(w);caps.push_back({q,bad,sz});return;
 }
 if(!stride)kernel();countB[connected]++;int na=-1;V boxes;
 auto accept=[&](int b){if(seen[b]==stamp)return false;seen[b]=stamp;boxes.push_back(b);auto *a=&row[b*stride];
  if(na<0){na=0;for(int j=0;j<stride;j++)if(a[j])buf[j]=a[j],active[na++]=j;}
  else for(int i=0;i<na;){int j=active[i];if((buf[j]&=a[j]))i++;else active[i]=active[--na];}
  return !na;};
 s.dfs(0,0,accept);
 if(na<0)emptyB[connected]++;
 else if(na){
  res[connected]++;sort(boxes.begin(),boxes.end());auto [it,fresh]=saved.emplace(boxes,Save{});auto &sv=it->second;
  if(fresh){
   set<int> ids;for(int i=0;i<na;i++)ids.insert(active[i]/2);int shown=0;long long fails=0;
   for(int j:ids)for(int ix:groups[j]){auto&e=caps[ix];for(int p=0;p<120;p++){bool fail=true;for(int b:boxes){
    int u=perm[b][p];if(!(e.bad[u/64]>>(u%64)&1)){fail=false;break;}}
    if(!fail)continue;fails++;
    if(!shown++ && saved.size()<=30){
     printf("Q %d",22+e.q.k);for(auto [x,y]:q.g)printf(" %d %d",x,y);for(auto [x,y]:e.q.g)printf(" %d %d",17+x,17+y);
     for(int i=0;i<5;i++)printf(" %d %d",12+perms[p][i],17+e.q.k+i);puts("");fflush(stdout);int sat;assert(scanf("%d",&sat)==1);if(sat)exit(6);
    }
   }}
   sv.nf=fails;
   if(saved.size()<=30){printf("signature %zu boxes %zu failing cap orders %lld\n",saved.size(),boxes.size(),fails);fflush(stdout);}
  }
  badJoin[connected]+=sv.nf;sv.freq[connected]++;
 }
 if((countB[0]+countB[1])%500000==0)stats();
}
int main(){start=time(0);init();generate(12);stats();map<pair<int,long long>,long long> dist;for(auto &e:saved)dist[{e.first.size(),e.second.nf}]+=e.second.freq[0]+e.second.freq[1];
 int i=0;for(auto &[p,n]:dist)if(i++<40)printf("boxes %d failorders %lld shores %lld\n",p.first,p.second,n);}
'''
def audit(n,ed,first):
    adj=[[] for _ in range(n)]
    for x,y in ed:adj[x].append(y);adj[y].append(x)
    assert all(len(s)==3 for s in adj)
    def var(a,b):
        x,y=sorted((a,b));return 1+x+y*(y-1)//2
    cs=[[-var(x,y)] for x,y in ed]
    for x,y,z in itertools.combinations(range(n),3):
        a,b,c=var(x,y),var(x,z),var(y,z)
        cs.extend(([-a,-b,c],[-a,b,-c],[a,-b,-c]))
    top=n*(n-1)//2+1
    for i,ns in enumerate(adj):
        vs=[var(x,y) for x,y in itertools.combinations(ns,2)]
        cs.append([-(top+i),*vs])
        cs.extend([-(top+i),-a,-b] for a,b in itertools.combinations(vs,2))
    with Solver(name='g4',bootstrap_with=cs) as s:
        if s.solve(assumptions=list(range(top,top+n))):
            m=set(s.get_model())
            c=[min([v]+[w for w in range(v) if var(w,v) in m]) for v in range(n)]
            assert all(c[x]!=c[y] for x,y in ed) and all(len({c[w] for w in ns})==2 for ns in adj)
            print("WITNESS",ed,c,flush=True);return 1
        core=list(s.get_core())
        if first:
            for a in list(core):
                sub=[x for x in core if x!=a]
                if not s.solve(assumptions=sub):core=sub
            print("first connected failing join edges",ed,"needed cubic triples",[a-top for a in core],flush=True)
    return 0
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(gen+search+driver)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    proc=subprocess.Popen(["./s"],cwd=p,stdout=subprocess.PIPE,stdin=subprocess.PIPE,text=True,bufsize=1)
    nq=0
    for line in proc.stdout:
        if line.startswith("Q "):
            a=list(map(int,line.split()[1:]));out=audit(a[0],list(zip(a[1::2],a[2::2])),nq==0);nq+=1
            proc.stdin.write(str(out)+"\n");proc.stdin.flush()
        else:print(line.rstrip(),flush=True)
    print("exit",proc.wait(),"independently audited",nq)
```
