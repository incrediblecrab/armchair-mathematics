```python
from itertools import combinations, permutations
from collections import deque
from functools import lru_cache
from pathlib import Path
import shutil, subprocess, tempfile
import networkx as nx

# Explicit k=4 ten-leaf star: use the previously verified central coloring.
# Prefer unused leaf profiles, then lexicographic order, among matching faces.
P4 = sorted(set("""111243321155431 111253454343211 111254321145432
111254321154321 111343212132123 112131235432112 112133211254312
112141235532112 112142211255421""".split()))
center = "111243321155431"
E = [(i,(i+1)%5) for i in range(5)]+[(j,i) for j in (5,6) for i in range(5)]
faces = [(j,i,(i+1)%5) for j in (5,6) for i in range(5)]
def edge(a,b):
    return tuple(sorted((a,b)))
def labels(s):
    return dict(zip((edge(*e) for e in E),map(int,s)))
def signature(lab,f):
    return tuple(lab[edge(a,b)] for a,b in combinations(f,2))
def compatible(a,b,q):
    return q-1 <= 4-(a&b).bit_count() <= q
palette = [i for i in range(512) if i.bit_count()==4]
def extend(lab,assigned):
    if len(assigned)==7:
        return assigned
    options=[]
    for i in range(7):
        if i not in assigned:
            cs=[x for x in palette if all(edge(i,j) not in lab or
                compatible(x,y,lab[edge(i,j)]) for j,y in assigned.items())]
            options.append((len(cs),i,cs))
    _,i,cs=min(options)
    for x in cs:
        ans=extend(lab,{**assigned,i:x})
        if ans is not None:return ans
    return None

core=labels(center)
col=dict(enumerate([51,51,23,15,77,15,204]))
used=set(); manifest=[]
for f in faces:
    sig=signature(core,f)
    options=[(s in used,s==center,s,u) for s in P4 for ff in faces for u in permutations(ff)
             if signature(labels(s),u)==sig]
    _,_,s,u=min(options)
    local=extend(labels(s),dict(zip(u,(col[v] for v in f))))
    assert local is not None
    mapping=dict(zip(u,f))
    for v in range(7):
        if v not in mapping:
            mapping[v]=len(col);col[mapping[v]]=local[v]
        assert col[mapping[v]]==local[v]
    for (a,b),q in labels(s).items():
        e=edge(mapping[a],mapping[b])
        assert e not in core or core[e]==q
        core[e]=q
    manifest.append((f,s,u));used.add(s)
assert all(compatible(col[a],col[b],q) for (a,b),q in core.items())
@lru_cache(None)
def pathcolors(a,b,d):
    if not d:return (a,) if a==b else ()
    for x in palette:
        if not (x&a):
            z=pathcolors(x,b,d-1)
            if z:return (a,)+z
    return ()
G=nx.Graph()
for (a,b),q in core.items():
    for d in (2*q,11-2*q):
        z=pathcolors(col[a],col[b],d)
        assert len(z)==d+1
        verts=[a]
        for x in z[1:-1]:
            v=len(col);col[v]=x;verts.append(v)
        nx.add_path(G,verts+[b])
assert all(col[v].bit_count()==4 and col[v]<512 for v in G)
assert all(not(col[a]&col[b]) for a,b in G.edges)
def odd_girth(G):
    adj=[[2*w+(1-(i%2)) for w in G[i//2]] for i in range(2*len(G))]
    best=len(G)+1
    for v in G:
        start=2*v;dist={start:0};queue=deque([start])
        while queue:
            i=queue.popleft();d=dist[i]+1
            if d>=best:continue
            for j in adj[i]:
                if j==start+1:
                    best=d;queue.clear();break
                if j not in dist:dist[j]=d;queue.append(j)
    return best
print("k4 star: leaves, distinct leaf profiles, V, E, planar, odd girth, verified palette:",
      len(manifest),len(used),len(G),G.number_of_edges(),nx.check_planarity(G)[0],odd_girth(G),(9,4),flush=True)
print("maps (center face, profile, ordered leaf face):",manifest,flush=True)

# Test the stronger recursive, unscaled k=5 closure, including all eligible K4
# profiles as internal blocks, not just as single centers. Build canonical root
# colors from the eight atom sizes rather than relying on a fractional LP.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Tri=array<int,3>; using Key=array<int,7>; using U=uint64_t;
struct Bits{
 array<U,8>b{};
 void add(int v){b[v/64]|=U(1)<<(v%64);}
 int size()const{int s=0;for(U x:b)s+=__builtin_popcountll(x);return s;}
 void meet(const Bits&z){for(int i=0;i<8;i++)b[i]&=z.b[i];}
};
using Dom=array<Bits,7>;
struct Law{Tri root;int id;};
struct Face{Tri v,q;int z,vm;};
struct Core{int n;string s;int q[7][7]{};vector<Face> fs;};
int masks[462],mid[2048],joint[462][462],lut[343][8][6],ans[7];
Bits full,compat[7][462];vector<Law> roots[343];vector<Key> keys;map<Key,int> ids;
vector<Core> blocks;vector<char> safe;bool risky[343];vector<int> watch[7];
int sig(int a,int b,int c){return (a*7+b)*7+c;}
bool good(int a,int b,int c){return max({a,b,c})*2<=a+b+c&&a+b+c<=13;}
void init(){
 int N=0;fill(mid,mid+2048,-1);
 for(int m=0;m<2048;m++)if(__builtin_popcount(m)==5){mid[m]=N;masks[N]=m;full.add(N++);}
 assert(N==462);
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){
  int r=joint[i][j]=__builtin_popcount(masks[i]&masks[j]);
  for(int q=1;q<=6;q++)if(q-1<=5-r&&5-r<=q)compat[q][i].add(j);
 }
 for(auto &a:lut)for(auto &b:a)fill(b,b+6,-1);
 for(int a=1;a<=6;a++)for(int b=1;b<=6;b++)for(int c=1;c<=6;c++)if(good(a,b,c)){
  int z=sig(a,b,c);
  for(int d=0;d<8;d++){
   int u=5-a+(d&1),v=5-b+((d>>1)&1),w=5-c+((d>>2)&1);
   if(min({u,v,w})<0||max({u,v,w})>5)continue;
   for(int t=0;t<=5;t++){
    int cnt[8]={11-15+u+v+w-t,5-u-v+t,5-u-w+t,u-t,5-v-w+t,v-t,w-t,t};
    if(*min_element(cnt,cnt+8)<0)continue;
    int pos=0;Tri m{};
    for(int s=0;s<8;s++)for(int j=0;j<cnt[s];j++,pos++)
     for(int i=0;i<3;i++)if(s>>i&1)m[i]|=1<<pos;
    assert(pos==11);for(int &x:m){x=mid[x];assert(x>=0);}
    array<pair<int,int>,3> pp{{{a,u},{b,v},{c,w}}};sort(pp.begin(),pp.end());
    Key key{pp[0].first,pp[1].first,pp[2].first,pp[0].second,pp[1].second,pp[2].second,t};
    auto [it,ins]=ids.emplace(key,keys.size());if(ins)keys.push_back(key);
    roots[z].push_back({m,it->second});lut[z][d][t]=it->second;
   }
  }
 }
}
void addblock(int n,const string&s,const vector<pair<int,int>>&E,const vector<Tri>&F){
 Core C{};C.n=n;C.s=s;
 for(int i=0;i<(int)E.size();i++){auto [v,w]=E[i];C.q[v][w]=C.q[w][v]=s[i]-'0';}
 for(auto f:F){auto [u,v,w]=f;Tri q{C.q[u][v],C.q[u][w],C.q[v][w]};
  assert(good(q[0],q[1],q[2]));C.fs.push_back({f,q,sig(q[0],q[1],q[2]),(1<<u)|(1<<v)|(1<<w)});}
 blocks.push_back(C);
}
void library(){
 vector<pair<int,int>> E;vector<Tri> F;
 for(int i=0;i<5;i++)E.push_back({i,(i+1)%5});
 for(int j:{5,6})for(int i=0;i<5;i++){E.push_back({j,i});F.push_back({j,i,(i+1)%5});}
 string s;while(cin>>s){assert(s.size()==15);addblock(7,s,E,F);}
 E.clear();F.clear();int idx[4][4]={};
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
  idx[i][j]=idx[j][i]=E.size();E.push_back({i,j});for(int h=j+1;h<4;h++)F.push_back({i,j,h});}
 vector<int> p{0,1,2,3};vector<vector<int>> aut;
 do{vector<int> v;for(auto [i,j]:E)v.push_back(idx[p[i]][p[j]]);aut.push_back(v);}
 while(next_permutation(p.begin(),p.end()));
 for(int id=0;id<46656;id++){
  int x=id;s="";for(int i=0;i<6;i++){s+='1'+x%6;x/=6;}
  bool ok=true;for(auto [u,v,w]:F)if(!good(s[idx[u][v]]-'0',s[idx[u][w]]-'0',s[idx[v][w]]-'0'))ok=false;
  if(!ok)continue;
  for(auto &t:aut){string z;for(int u:t)z+=s[u];if(z<s){ok=false;break;}}
  if(ok)addblock(4,s,E,F);
 }
}
int faceid(const Face&f){
 auto [u,v,w]=f.v;int a=ans[u],b=ans[v],c=ans[w];
 int x=f.q[0]+joint[a][b]-5,y=f.q[1]+joint[a][c]-5,z=f.q[2]+joint[b][c]-5;
 assert(min({x,y,z})>=0&&max({x,y,z})<=1);
 int id=lut[f.z][x+2*y+4*z][__builtin_popcount(masks[a]&masks[b]&masks[c])];assert(id>=0);return id;
}
void setup(const Core&C){
 for(auto &v:watch)v.clear();
 for(int j=0;j<(int)C.fs.size();j++)if(risky[C.fs[j].z])for(int i:C.fs[j].v)watch[i].push_back(j);
}
bool dfs(const Core&C,int todo,const Dom&d){
 if(!todo)return true;
 int i=-1,best=999;
 for(int m=todo;m;m&=m-1){int v=__builtin_ctz(m),size=d[v].size();if(size<best){best=size;i=v;}}
 if(!best)return false;todo^=1<<i;
 for(int j=0;j<8;j++)for(U bits=d[i].b[j];bits;bits&=bits-1){
  int c=64*j+__builtin_ctzll(bits);ans[i]=c;bool ok=true;
  for(int l:watch[i])if(!(C.fs[l].vm&todo)&&!safe[faceid(C.fs[l])]){ok=false;break;}
  if(!ok)continue;Dom a=d;
  for(int m=todo;m;m&=m-1){int v=__builtin_ctz(m);if(C.q[i][v])a[v].meet(compat[C.q[i][v]][c]);}
  if(dfs(C,todo,a))return true;
 }
 return false;
}
bool extend(const Core&C,const Face&f,const Law&l){
 if(!safe[l.id])return false;int todo=((1<<C.n)-1)^f.vm;Dom d;d.fill(full);
 for(int i=0;i<3;i++){int v=f.v[i],a=ans[v]=l.root[i];
  for(int u=0;u<C.n;u++)if(C.q[u][v])d[u].meet(compat[C.q[u][v]][a]);}
 if(!dfs(C,todo,d))return false;
 for(int i=0;i<C.n;i++)for(int j=i+1;j<C.n;j++)if(C.q[i][j]){
  int delta=5-joint[ans[i]][ans[j]];assert(C.q[i][j]-1<=delta&&delta<=C.q[i][j]);}
 for(int i=0;i<3;i++)assert(ans[f.v[i]]==l.root[i]);
 for(auto &t:C.fs)assert(safe[faceid(t)]);
 return true;
}
void refresh(){
 fill(risky,risky+343,false);for(int z=0;z<343;z++)for(auto&l:roots[z])if(!safe[l.id])risky[z]=true;
}
int main(){
 init();library();safe.assign(keys.size(),true);
 cout<<"k5 blocks "<<blocks.size()<<" distinct initial law orbits "<<keys.size()<<endl;
 for(int r=1;;r++){
  refresh();auto next=safe;int ok[2]={},miss[2]={};
  for(auto&C:blocks){setup(C);int i=C.n==4;
   for(auto&f:C.fs)for(auto&l:roots[f.z])if(safe[l.id]){
    if(extend(C,f,l))ok[i]++;else{miss[i]++;next[l.id]=false;}}}
  cout<<"round "<<r<<" bipyramid pass/fail "<<ok[0]<<"/"<<miss[0]<<" K4 pass/fail "<<ok[1]<<"/"<<miss[1]
      <<" surviving law orbits "<<count(next.begin(),next.end(),1)<<endl;
  if(next==safe)break;safe=next;
 }
 int passed[2]={},missed[2]={};map<Tri,int> bytype;
 for(int i=0;i<(int)keys.size();i++)if(safe[i]){auto t=keys[i];bytype[{t[0],t[1],t[2]}]++;}
 for(auto&C:blocks){setup(C);bool ok=false;
  for(auto&l:roots[C.fs[0].z])if(extend(C,C.fs[0],l)){ok=true;break;}
  if(ok)passed[C.n==4]++;else{if(missed[C.n==4]<5)cout<<"unresolved "<<C.n<<" "<<C.s<<endl;missed[C.n==4]++;}}
 cout<<"center passes/misses bipyramid "<<passed[0]<<"/"<<missed[0]<<" K4 "<<passed[1]<<"/"<<missed[1]
     <<" supported triangle types "<<bytype.size()<<endl;
}
'''
lib="""111251234643211 111252123543211 111253212443211 111254321143213
111254321165431 111341234532121 111343212143214 112151235632112
112152124532112 112153211232134 112153211254312 112153211265421
112241235532111 112243211154313 112263211354311 112621235132115
113141236532121 113142121232145 113143212165412 114641231532151
121262112454211 121331245421121 122142111243134 122162113443112
123131245421121 131362121454121"""
with tempfile.TemporaryDirectory() as td:
    f=Path(td)/"test.cpp";f.write_text(src);exe=str(Path(td)/"test")
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(f),"-o",exe],check=True)
    try:
        p=subprocess.run([exe],input=lib,text=True,capture_output=True,timeout=235)
        print(p.stdout,end="");print(p.stderr,end="");p.check_returncode()
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(),end="")
        print("Time limit; only completed closure rounds count.")
```
