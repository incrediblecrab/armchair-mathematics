```python
import ctypes as ct
import gzip, json, shutil, subprocess, tempfile, time
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import numpy as np

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="p8-game-"))
# This run is self-contained: it does not depend on files from another turn.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t; using B=vector<U>; using C=array<int,5>;
int code(C c){int k=0;for(int x:c)k=16*k+x;return k;}
struct Hash{size_t operator()(B const& b)const{
 U h=0x9e3779b97f4a7c15ULL;for(U x:b)h=(h^(x+(h>>23)))*0xbf58476d1ce4e5b9ULL;return h^(h>>31);
}};
struct Pool{
 unordered_map<B,int,Hash> table; vector<B const*> a; unordered_map<U,int> mem;
 int put(B b){auto p=table.emplace(move(b),int(a.size()));if(p.second)a.push_back(&p.first->first);return p.first->second;}
 int both(int x,int y){if(x==y)return x;if(x>y)swap(x,y);
 U key=(U(x)<<32)|unsigned(y);auto it=mem.find(key);if(it!=mem.end())return it->second;
 B const &s=*a[x],&t=*a[y]; B b(s.size());bool sx=true,sy=true;
 for(size_t w=0;w<b.size();w++){b[w]=s[w]&t[w];sx&=(b[w]==s[w]);sy&=(b[w]==t[w]);}
 int z=sx?x:sy?y:put(move(b));mem.emplace(key,z);return z;}
};
struct Link{int v,g[13];};
struct Layout{
 vector<C> rows;vector<int> index;array<vector<Link>,5> links;
 Layout():index(1<<20,-1){
  array<vector<vector<int>>,6> comb;comb[0].push_back({});
  for(int j=1;j<=5;j++)for(auto const& p:comb[j-1])for(int x=p.empty()?0:p.back();x<13;x++){
   auto q=p;q.push_back(x);comb[j].push_back(move(q));}
  for(auto const& p:comb[5]){C c;copy(p.begin(),p.end(),c.begin());index[code(c)]=rows.size();rows.push_back(c);}
  auto prev=index;
  for(int j=4;j>=0;j--){vector<int> nxt(1<<20,-1);
   for(auto const& d:comb[j])for(auto const& s:comb[5-j]){
    C c;copy(d.begin(),d.end(),c.begin());copy(s.begin(),s.end(),c.begin()+j);
    Link L;L.v=s.front();nxt[code(c)]=links[4-j].size();
    for(int x=0;x<13;x++){C b=c;b[j]=x;sort(b.begin(),b.begin()+j+1);L.g[x]=prev[code(b)];}
    links[4-j].push_back(L);
   }prev.swap(nxt);
  }
 }
};
bool has(B const& b,int i){return (b[i>>6]>>(i&63))&1;}
void setbit(B &b,int i){b[i>>6]|=U(1)<<(i&63);}
extern "C" const char* solve(int* A,int* ts,int nt,int* rules,int nr,int* req,int nq){
 static Layout L;static string result;
 const int n=13,N=n+nt,W=(N+63)/64; vector<int> id(8192,-1);
 vector<B> adj(N,B(W));vector<vector<int>> nb(n);vector<int> label(N);
 for(int v=0;v<n;v++){label[v]=v;for(int x=0;x<n;x++)if(x==v||((A[v]>>x)&1)){nb[v].push_back(x);setbit(adj[v],x);}}
 for(int a=0;a<nt;a++){int i=n+a,t=ts[a];id[t]=i;label[i]=n+t;
  for(int v=0;v<n;v++)if((t>>v)&1)setbit(adj[v],i);}
 int last=-1;unordered_map<int,pair<vector<int>,B>> groups;
 for(int k=0;k<nr;k++){
  int u=rules[3*k],x=rules[3*k+1],y=rules[3*k+2];if(last!=u){groups.clear();last=u;}
  for(int h:{x,y})if(!groups.count(h)){auto &g=groups[h];g.second.assign(W,0);
   int f=8191^u;for(int s=f;;s=(s-1)&f){int i=id[s|h];if(i>=0){g.first.push_back(i);setbit(g.second,i);}if(!s)break;}}
  auto const &b=groups[y].second;for(int i:groups[x].first)for(int w=0;w<W;w++)adj[i][w]|=b[w];
 }
 B full(W,~U(0));if(N%64)full.back()=(U(1)<<(N%64))-1;
 for(int a=0;a<nt;a++){int i=n+a;for(int w=0;w<W;w++)adj[i][w]=full[w]&~adj[i][w];
  adj[i][0]=(adj[i][0]&~U(8191))|unsigned(ts[a]);setbit(adj[i],i);}
 Pool p;vector<int> safe;int nc=L.rows.size();
 for(C c:L.rows){B b=full;for(int v:c)for(int w=0;w<W;w++)b[w]&=~adj[v][w];safe.push_back(p.put(move(b)));}
 vector<int> S=safe;vector<vector<int>> hist,reachable;
 unordered_map<int,int> reachcache;ostringstream out;
 while(true){
  long long count=0;vector<int> R;R.reserve(nc);
  for(int s:S){auto it=reachcache.find(s);if(it==reachcache.end()){
    B b(W);auto const& z=*p.a[s];for(int w=0;w<W;w++){U q=z[w];while(q){
     auto const& g=adj[64*w+__builtin_ctzll(q)];q&=q-1;for(int j=0;j<W;j++)b[j]|=g[j];}}
    it=reachcache.emplace(s,p.put(move(b))).first;}
   R.push_back(it->second);for(U x:*p.a[s])count+=__builtin_popcountll(x);}
  out<<"R "<<count<<"\n";hist.push_back(S);reachable.push_back(R);
  for(auto const& layer:L.links){vector<int> T;T.reserve(layer.size());
   for(auto const& lk:layer){int z=-1;for(int x:nb[lk.v]){int i=R[lk.g[x]];z=z<0?i:p.both(z,i);}T.push_back(z);}
   R.swap(T);}
  for(int i=0;i<nc;i++)R[i]=p.both(R[i],S[i]);
  if(R==S)break;S.swap(R);
 }
 int first=-1;for(int j=0;j<nq;j++){C c;copy(req+6*j,req+6*j+5,c.begin());
  if(!has(*p.a[S[L.index[code(c)]]],req[6*j+5])){out<<"L "<<j<<"\n";if(first<0)first=j;}}
 unordered_set<U> seen;
 function<void(int,int)> prove=[&](int row,int r){
  U key=(U(row)<<32)|unsigned(r);if(!seen.insert(key).second)return;
  int d=0;while(has(*p.a[hist.at(d)[row]],r))d++;C c=L.rows[row],move{},D;int target=-1;
  function<bool(int)> search=[&](int j){if(j==5){D=move;sort(D.begin(),D.end());target=L.index[code(D)];
     return !has(*p.a[reachable[d-1][target]],r);}
   for(int x:nb[c[j]]){move[j]=x;if(search(j+1))return true;}return false;};
  if(!search(0))throw logic_error("missing strategy");
  out<<"P "<<d;for(int v:c)out<<" "<<v;out<<" "<<label[r];for(int v:move)out<<" "<<v;out<<"\n";
  auto const& b=*p.a[safe[target]];for(int w=0;w<W;w++){U q=b[w]&adj[r][w];while(q){
    int i=64*w+__builtin_ctzll(q);q&=q-1;if(has(*p.a[hist[d-1][target]],i))throw logic_error("bad child");prove(target,i);}}
 };
 if(first>=0){C c;copy(req+6*first,req+6*first+5,c.begin());prove(L.index[code(c)],req[6*first+5]);}
 result=out.str();return result.c_str();
}
'''
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert compiler, "no local C++ compiler"
(work/"game.cpp").write_text(cpp)
subprocess.run([compiler,"-O3","-std=c++17","-shared","-fPIC",str(work/"game.cpp"),
                "-o",str(work/"game.so")],check=True)
solve=ct.CDLL(str(work/"game.so")).solve
ptr=np.ctypeslib.ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
solve.argtypes=[ptr,ptr,ct.c_int,ptr,ct.c_int,ptr,ct.c_int]
solve.restype=ct.c_char_p

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def mask(s):
    v=0
    for x in s: v|=1<<x
    return v

pairs=list(combinations(range(5),2))
def seed(m):
    A=[0]*12
    for x,y in ([(i,i+1) for i in range(6)]+[(i,i+7) for i in range(5)]
                +[(6,i+7) for i in range(5)]
                +[(7+x,7+y) for j,(x,y) in enumerate(pairs) if m>>j&1]):
        A[x]|=1<<y; A[y]|=1<<x
    return A

def extend(A,t):
    return [v|(((t>>i)&1)<<len(A)) for i,v in enumerate(A)]+[t]

def orbit(m):
    w=[6,11,10,9,8,7]; A=seed(m)
    if not all(A[7]>>i&1 for i in w[:-1]): return (m,)
    h=sum(1<<j for j,(x,y) in enumerate(pairs) if A[w[x]]>>w[y]&1)
    return tuple(sorted({m,h}))

def pieces(A,U):
    end=0
    for i in bits(U):
        d=(A[i]&U).bit_count()
        if d>2:return ()
        if d<2:end|=1<<i
    out=[]
    while U:
        if not (end&U):return ()
        x=next(bits(end&U)); p=[]
        while True:
            p.append(x);U^=1<<x; q=A[x]&U
            if not q:break
            x=next(bits(q))
        out.append(tuple(p))
    return out

def ori(p):return (p,) if len(p)==1 else (p,p[::-1])
def check(A,p):
    return len(p)==len(set(p))==8 and all(bool(A[p[i]]>>p[j]&1)==(j==i+1)
             for i in range(8) for j in range(i+1,8))

def clauses(A,two=False):
    n=len(A)
    for s in combinations(range(n),6 if two else 7):
        U=mask(s); f=pieces(A,U)
        if len(f)==1:
            for p in ori(f[0]):
                x=1<<p[-1]
                if two:
                    yield U,x,0,p+(n,n+1)
                    yield U,0,x,(n,n+1)+p[::-1]
                else:yield U,x,0,p+(n,)
        elif len(f)==2:
            for l,r in ([f,f[::-1]] if two else [f]):
                for p in ori(l):
                    for q in ori(r):
                        x=1<<p[-1];y=1<<q[0]
                        if two:yield U,x,y,p+(n,n+1)+q
                        else:yield U,x|y,0,p+(n,)+q

def one(A):
    full=(1<<len(A))-1;bad=[None]*(full+1)
    for U,x,_,p in clauses(A):
        f=full^U;s=f
        while True:
            bad[x|s]=p
            if not s:break
            s=(s-1)&f
    return bad

required=[(tuple(range(5)),6)]+[(tuple(j for j in range(6) if j!=i),7+i) for i in range(5)]
def branch(A,bad):
    n=len(A);full=(1<<n)-1;N=[x|1<<i for i,x in enumerate(A)]
    F=np.array([p is None for p in bad],dtype=np.int32)
    for i in range(n):
        k=1<<i;f=F.reshape(-1,2*k);f[:,k:]+=f[:,:k]
    guard=[0]*(1<<n)
    for u in range(1,len(guard)):
        b=u&-u;guard[u]=guard[u^b]|N[b.bit_length()-1]
    best=None
    for C,r in required:
        for mv in product(*(tuple(bits(N[x])) for x in C)):
            V=mask(mv)
            if N[r]&~guard[V]:continue
            f=full^V
            key=(int(F[f]-F[f&~(1<<r)]),r,tuple(sorted(mv)),C,mv)
            if best is None or key<best:best=key
    count,r,D,C,mv=best
    raw=[t for t in range(full+1) if t>>r&1 and not t&mask(D)]
    ts=[t for t in raw if bad[t] is None]
    assert len(ts)==count
    rej={t:bad[t] for t in raw if bad[t] is not None}
    assert all(check(extend(A,t),p) for t,p in rej.items())
    return C,r,mv,D,ts,rej

def array(x):return np.ascontiguousarray(x,dtype=np.int32)
def game(m,t,b):
    A=extend(seed(m),t);single=one(A);ts=[v for v,p in enumerate(single) if p is None]
    rr=list(clauses(A,True))
    # Verify each forbidden-edge clause on its two minimal masks. Additional
    # bits outside U cannot change the path it certifies.
    for U,x,y,p in rr:
        assert check(extend(extend(A,x),y|(1<<13)),p)
    req=[list(c)+[r] for c,r in required+[(b[3],12)]]
    raw=solve(array(A),array(ts),len(ts),array([v[:3] for v in rr]),len(rr),
              array(req),len(req)).decode().splitlines()
    out={x:[] for x in 'RLP'}
    for l in raw:
        k,*v=l.split();out[k].append(list(map(int,v)))
    # In a proof row: rank, sorted sources, robber, labelled destinations.
    # An unnamed robber of mask t is encoded as 13+t.
    rec=dict(m=m,t=t,root=b,types=len(ts),counts=[v[0] for v in out["R"]],
             lost=[v[0] for v in out["L"]],proof=out["P"])
    if rec["lost"]:
        rec["single_path_patterns"]=sorted({p for p in single if p is not None})
        rec["pair_path_patterns"]=[p for U,x,y,p in rr]
        with gzip.open(work/f"{m}-{t}.json.gz","wt") as f:json.dump(rec,f,separators=(",",":"))
    return rec

roots={};zero=[];invalid=[]
for m in range(1024):
    if min(orbit(m))!=m:continue
    A=seed(m)
    if any(len(pieces(A,mask(s)))==1 for s in combinations(range(12),8)):
        invalid.extend(orbit(m));continue
    b=branch(A,one(A))
    if not b[4]:zero.extend(orbit(m))
    else:roots[m]=b
assert len(invalid)==780 and len(zero)==41
order=[267,571]+sorted(set(roots)-{267,571},reverse=True)
print("Positive-domain canonical roots:",len(roots),"order: 267,571 then descending.",
      "Preparation seconds:",round(time.monotonic()-start,2),flush=True)
closed=[];open_=[];branchhist=Counter();examples=[];done=[]
for m in order:
    if time.monotonic()-start>242:break
    b=roots[m]; results=[]
    for t in b[4]:
        rec=game(m,t,b);results.append(rec)
        branchhist[bool(rec['lost'])]+=1
    yes=all(r['lost'] for r in results)
    (closed if yes else open_).extend(orbit(m));done.append(m)
    if m in (267,571,1023) or (yes and len(examples)<2):
        print("ROOT",m,"orbit",orbit(m),"C,r,move",b[:3],"branches",
              [(r['t'],r['types'],r['counts'],r['lost'],len(r['proof'])) for r in results],flush=True)
        if yes and m not in (267,571):
            examples.append(m)
            for r in results:
                print("strategy rows",m,r['t'],r['proof'][:8],flush=True)
    if len(done)%25==0:print("Progress",len(done),len(closed),len(open_),round(time.monotonic()-start,1),flush=True)
print("Completed canonical roots",len(done),"next",order[len(done):len(done)+1],
      "branch lost/survived",branchhist[True],branchhist[False],flush=True)
print("CLOSED labelled",sorted(closed),"\nSURVIVING labelled",sorted(open_),
      "\nUNTESTED representatives",order[len(done):],"\nseconds",round(time.monotonic()-start,2),flush=True)
```
