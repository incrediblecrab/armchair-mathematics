```python
import base64, ctypes, math, shutil, subprocess, tempfile, time, zlib
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using G=vector<vector<int>>;
int bit(int x){return 1<<x;}
int low(int x){return __builtin_ctz((unsigned)x);}
int pc(int x){return __builtin_popcount((unsigned)x);}
string root(const G&g,int x,int a,int s){
 int id[30],q[30],anchor[30]; fill(id,id+30,-1);
 int end=1; id[x]=0;q[0]=x;anchor[x]=a;string z;
 for(int h=0;h<end;h++){
  int u=q[h],d=g[u].size(),j=find(g[u].begin(),g[u].end(),anchor[u])-g[u].begin();
  assert(j<d);z+=char(d);
  for(int t=0;t<d;t++,j=(j+s+d)%d){
   int v=g[u][j];if(id[v]<0){id[v]=end;q[end++]=v;anchor[v]=u;}z+=char(id[v]);
  }
 }
 assert(end==(int)g.size());return z;
}
string canon(const G&g){
 int best=2000000000;string ans;
 for(int x=0;x<(int)g.size();x++){
  int d=g[x].size();
  for(int i=0;i<d;i++)for(int s:{1,-1}){
   int a=g[x][i],b=g[x][(i+s+d)%d],c=g[x][(i-s+d)%d];
   int tag=((d*32+int(g[a].size()))*32+int(g[b].size()))*32+int(g[c].size());
   if(tag>best)continue;
   string z=root(g,x,a,s);if(tag<best||z<ans){best=tag;ans=z;}
  }
 }
 return ans;
}
G dual(const G&g){
 using F=array<int,3>; set<F> seen;vector<F> fs;
 for(int v=0;v<(int)g.size();v++)for(int j=0;j<(int)g[v].size();j++){
  F f={v,g[v][j],g[v][(j+1)%g[v].size()]},k=f;sort(k.begin(),k.end());
  if(seen.insert(k).second)fs.push_back(f);
 }
 int n=fs.size();assert(n==24);map<pair<int,int>,int> left;G h(n);
 for(int i=0;i<n;i++)for(int j=0;j<3;j++)
  assert(left.emplace(make_pair(fs[i][j],fs[i][(j+1)%3]),i).second);
 for(int i=0;i<n;i++)for(int j=0;j<3;j++)
  h[i].push_back(left.at({fs[i][(j+1)%3],fs[i][j]}));
 return h;
}
int comp[28],num,alpha,*output;
void bk(int r,int p,int x){
 if(!p){if(!x){if(output)output[num]=r;num++;alpha=max(alpha,pc(r));}return;}
 int todo=p&~comp[low(p|x)];
 while(todo){int v=low(todo),b=bit(v);todo^=b;bk(r|b,p&comp[v],x&comp[v]);p^=b;x|=b;}
}
extern "C" int listsets(const int*a,int*out){
 int all=bit(28)-1;for(int i=0;i<28;i++)comp[i]=all^(a[i]|bit(i));
 num=alpha=0;output=out;bk(0,all,0);assert(num>0&&num<=26244);return num;
}
using Arr=array<int,28>;
int labels[10],indexOf[32],support[1024],calls;
void init(){
 int k=0;
 for(int m=0;m<32;m++)if(pc(m)==2){labels[k]=m;indexOf[m]=k++;}
 for(int d=1;d<1024;d++){
  int t=low(d);support[d]=support[d^(1<<t)];
  for(int j=0;j<10;j++)if(!(labels[t]&labels[j]))support[d]|=1<<j;
 }
}
bool color(const Arr&a,Arr d,int queue){
 if(++calls>8000)return false;
 while(queue){
  int i=low(queue);queue^=bit(i);
  for(int v=a[i];v;v&=v-1){
   int j=low(v),e=d[j]&support[d[i]];if(!e)return false;
   if(e!=d[j]){d[j]=e;queue|=bit(j);}
  }
 }
 int best=11,i=-1;
 for(int j=0;j<28;j++){int k=pc(d[j]);if(k>1&&k<best){best=k;i=j;}}
 if(i<0){
  for(int j=0;j<28;j++)for(int v=a[j];v;v&=v-1)
   assert(!(labels[low(d[j])]&labels[low(d[low(v)])]));
  return true;
 }
 for(int z=d[i];z&&calls<=8000;z&=z-1){d[i]=z&-z;if(color(a,d,bit(i)))return true;}
 return false;
}
void emit(const G&g,ofstream&f){
 G h=dual(g);Arr orig={};for(int i=0;i<24;i++)for(int j:h[i]){orig[i]|=bit(j);f<<j<<' ';}
 set<string> keys;
 for(int x=0;x<24;x++)for(int j=0;j<3;j++){
  int a=h[x][j],b=h[x][(j+1)%3],c=h[x][(j+2)%3];
  if(!keys.insert(min(root(h,x,a,1),root(h,x,a,-1))).second)continue;
  Arr v=orig;v[x]=bit(a);v[b]^=bit(x);v[c]^=bit(x);
  auto edge=[&](int i,int j){v[i]|=bit(j);v[j]|=bit(i);};
  int pent[5]={x,24,25,26,27};Arr d;d.fill(1023);int queue=0;
  for(int t=0;t<5;t++){
   int u=pent[t];edge(u,pent[(t+1)%5]);queue|=bit(u);
   d[u]=bit(indexOf[bit(t)|bit((t+2)%5)]);
  }
  edge(b,24);edge(c,27);
  for(int u=0;u<28;u++){
   assert(pc(v[u])==(u==25||u==26?2:3));
   for(int z=v[u];z;z&=z-1){int t=low(z);assert((v[t]&bit(u))&&!(v[t]&v[u]));}
  }
  int nm=listsets(v.data(),nullptr);
  calls=0;bool ok=color(v,d,queue);
  f<<3*x+j<<' '<<(ok?alpha:-alpha)<<' '<<nm<<' ';
 }
 f<<'\n';
}
extern "C" void inventory(const char*path){
 init();ofstream f(path);assert(f.good());
 vector<G> layer={{{1,2,3},{0,3,2},{0,1,3},{0,2,1}}};
 for(int n=4;n<14;n++){
  unordered_set<string> seen;vector<G> next;
  for(const G&g:layer)for(int v=0;v<n;v++){
   int d=g[v].size();
   for(int k=1;k<=3&&k<d;k++)for(int st=0;st<d;st++){
    auto z=[&](int i){return g[v][(st+i)%d];};
    int mn=30,threes=0;
    for(int u=0;u<n;u++){
     int du=u==v?d-k+2:int(g[u].size())+(u==z(0)||u==z(k));
     mn=min(mn,du);threes+=(du==3);
    }
    if(mn<k+2||threes+(k==1)>2*(13-n))continue;
    G h=g;h.push_back({});
    for(int i=0;i<=k;i++)h[n].push_back(z(i));
    h[n].push_back(v);h[v]={z(0),n};
    for(int i=k;i<d;i++)h[v].push_back(z(i));
    for(int i=0;i<=k;i++){
     auto&r=h[z(i)];auto p=find(r.begin(),r.end(),v);assert(p!=r.end());
     if(!i)r.insert(p,n);else if(i==k)r.insert(p+1,n);else *p=n;
    }
    if(!seen.insert(canon(h)).second)continue;
    if(n==13)emit(h,f);else next.push_back(move(h));
   }
  }
  layer=move(next);
 }
}
'''
def rebuild(rot, m):
    x,j = divmod(m,3)
    a,b,c = (rot[x][(j+t)%3] for t in range(3))
    h = [sum(1<<int(u) for u in row) for row in rot] + [0]*4
    h[x] = 1<<a
    h[b] ^= 1<<x
    h[c] ^= 1<<x
    for u,v in [(x,24),(24,25),(25,26),(26,27),(27,x),(b,24),(c,27)]:
        h[u] |= 1<<v
        h[v] |= 1<<u
    return h

def integerize(values, lim):
    vals = [Fraction(float(v)).limit_denominator(lim) for v in values]
    d = math.lcm(*(v.denominator for v in vals))
    return [v.numerator*(d//v.denominator) for v in vals], d

def lp(h, expected):
    a = np.array(h,dtype=np.int32)
    n = lib.listsets(a.ctypes.data_as(ip),storage.ctypes.data_as(ip))
    assert n == expected
    masks = storage[:n]
    B = ((masks[:,None]>>bits)&1).astype(np.int8)
    res = linprog(np.ones(n),A_ub=-B.T,b_ub=-np.ones(28),method="highs-ds")
    if not res.success: raise RuntimeError(res.message)
    ix = np.flatnonzero(res.x>1e-10)
    for lim in (10000,1000000,100000000):
        z,d = integerize(res.x[ix],lim)
        w,e = integerize(-res.ineqlin.marginals,lim)
        if min(z+w)<0 or sum(w)*d != sum(z)*e: continue
        dt = np.int64 if max(sum(z),sum(w),d,e)<2**62 else object
        if min(B[ix].T@np.array(z,dtype=dt))<d or max(B@np.array(w,dtype=dt))>e: continue
        return Fraction(sum(w),e),w,([(int(masks[i]),j) for i,j in zip(ix,z)],d)
    raise ArithmeticError("Uncertified LP")

def positive(h,w):
    @lru_cache(None)
    def mw(s):
        if not s: return 0
        b=s&-s; i=b.bit_length()-1
        return max(mw(s^b),w[i]+mw((s^b)&~h[i]))
    A=mw((1<<len(h))-1)
    edges=[(i,j) for i in range(len(h)) for j in range(i) if h[i]>>j&1]
    import networkx as nx
    G=nx.Graph(edges)
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    assert len(G)==28 and max(dict(G.degree()).values())==3 and 3*sum(w)>8*A
    return edges,w,sum(w),A,3*sum(w)-8*A

with tempfile.TemporaryDirectory(prefix="ht-orbits-",dir=".") as tmp:
    work=Path(tmp).resolve()
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-std=c++17","-O3","-fPIC","-shared","-","-o",str(work/"lib.so")],
                   input=source,text=True,check=True)
    lib=ctypes.CDLL(str(work/"lib.so"))
    ip=ctypes.POINTER(ctypes.c_int32)
    lib.inventory.argtypes=[ctypes.c_char_p];lib.inventory.restype=None
    lib.listsets.argtypes=[ip,ip];lib.listsets.restype=ctypes.c_int
    lib.inventory(bytes(work/"inventory"))
    bits=np.arange(28,dtype=np.int32)
    storage=np.empty(26244,dtype=np.int32)
    records=[];hard=[];alphas=Counter();easy=0;nm_total=0
    for g,line in enumerate((work/"inventory").read_text().splitlines()):
        r=list(map(int,line.split()))
        records.append([r[i:i+3] for i in range(0,72,3)])
        assert (len(r)-72)%3==0
        for m,al,nm in zip(r[72::3],r[73::3],r[74::3]):
            nm_total+=nm;alphas[abs(al)]+=1
            if al>0: easy+=1
            else: hard.append((g,m,nm))
    assert len(records)==2472 and easy+len(hard)==156470
    print("All replacements: exact alpha histogram",sorted(alphas.items()),
          "maximal sets enumerated in total",nm_total,flush=True)
    print("Exactly 5/2 by verified 5:2 coloring and pentagon dual:",
          easy,"remaining LPs:",len(hard),"seconds:",round(time.monotonic()-start,1),flush=True)
    hist=Counter();best=None;done=0
    for k,(g,m,nm) in enumerate(hard):
        if time.monotonic()-start>267: break
        h=rebuild(records[g],m)
        q,w,cover=lp(h,nm)
        done+=1;hist[q]+=1
        if best is None or q>best[0]: best=(q,g,m,h,w,cover)
        if 3*q>8:
            print("VIOLATION chi_f =",q,"(edges,w,W,A,D):",positive(h,w),"cover:",cover,flush=True)
            break
    print("Additional exact optima:",[(str(q),k) for q,k in sorted(hist.items())],
          "hard ranks completed: [0,",done,") of",len(hard),flush=True)
    if best:
        q,g,m,h,w,cover=best
        print("Highest additional optimum:",str(q),"base rotation rows:",records[g],
              "mark:",m,"integer weights:",w,"cover (mask,multiplicity; denominator):",cover)
    if done<len(hard) and (best is None or best[0]<=Fraction(8,3)):
        print("Self-contained native enumerator for fresh runs (zlib/base85):",
              base64.b85encode(zlib.compress(source.encode(),9)).decode())
```
