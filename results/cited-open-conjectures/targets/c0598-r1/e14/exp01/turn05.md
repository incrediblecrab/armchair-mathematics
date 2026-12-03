```python
from itertools import combinations, permutations, product
from pathlib import Path
import ctypes as ct, hashlib, json, shutil, subprocess, tempfile, time
import numpy as np

start=time.monotonic()
work=Path(tempfile.mkdtemp(prefix="p8-feasible-"))
live=list(map(int,"31 47 63 74 75 79 95 110 111 119 126 127 175 191 238 239 247 254 255 269 271 328 329 330 331 333 335 351 364 365 366 367 375 380 382 383 397 399 461 463 492 493 494 495 503 508 510 511 523 527 539 543 575 586 587 591 603 607 622 623 635 638 639 777 779 781 783 799 813 827 831 840 841 842 843 845 847 856 858 859 863 873 876 877 878 879 891 892 894 895 905 909 911 937 941 959 968 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023".split()))
# A feasible unnamed type must coexist with a reply to EVERY required move.
# Use the fixed-point reply sets here, not just immediate safety. Removing a
# type this way does not add cop vertices or require a common edge setting
# for two different plays.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;using B=vector<U>;using C=array<int,5>;
int wt(B const& b){int k=0;for(U x:b)k+=__builtin_popcountll(x);return k;}
bool has(B const& b,int i){return (b[i>>6]>>(i&63))&1;}
void setb(B &b,int i){b[i>>6]|=U(1)<<(i&63);}
template<class F> void each(B const& b,F f){for(int w=0;w<int(b.size());w++){U x=b[w];while(x){
 int i=64*w+__builtin_ctzll(x);x&=x-1;f(i);}}}
struct H{size_t operator()(B const& b)const{U h=987654321;for(U x:b)h=(h^(x+(h>>23)))*0xbf58476d1ce4e5b9ULL;return h^(h>>31);}};
struct Pool{unordered_map<B,int,H> map;vector<B const*> a;unordered_map<U,int> mem;
 int put(B b){auto p=map.emplace(move(b),int(a.size()));if(p.second)a.push_back(&p.first->first);return p.first->second;}
 int meet(int x,int y){if(x==y)return x;if(x>y)swap(x,y);U k=(U(x)<<32)|unsigned(y);
 auto it=mem.find(k);if(it!=mem.end())return it->second;auto &s=*a[x],&t=*a[y];
 B b(s.size());bool sx=true,sy=true;for(int w=0;w<int(b.size());w++){b[w]=s[w]&t[w];sx&=b[w]==s[w];sy&=b[w]==t[w];}
 int z=sx?x:sy?y:put(move(b));mem.emplace(k,z);return z;}
};
int code(C c){int k=0;for(int v:c)k=16*k+v;return k;}
struct Link{int v,g[13];};
struct Layout{vector<C> rows;vector<int> idx;array<vector<Link>,5> links;
 Layout():idx(1<<20,-1){array<vector<vector<int>>,6> F;F[0].push_back({});
  for(int j=1;j<=5;j++)for(auto const& d:F[j-1])for(int x=d.empty()?0:d.back();x<13;x++){auto q=d;q.push_back(x);F[j].push_back(move(q));}
  for(auto &d:F[5]){C c;copy(d.begin(),d.end(),c.begin());idx[code(c)]=rows.size();rows.push_back(c);}
  auto prev=idx;for(int j=4;j>=0;j--){vector<int> next(1<<20,-1);
   for(auto &d:F[j])for(auto &s:F[5-j]){C c;copy(d.begin(),d.end(),c.begin());copy(s.begin(),s.end(),c.begin()+j);
    Link L;L.v=s[0];next[code(c)]=links[4-j].size();
    for(int x=0;x<13;x++){C b=c;b[j]=x;sort(b.begin(),b.begin()+j+1);L.g[x]=prev[code(b)];}
    links[4-j].push_back(L);}prev.swap(next);}
 }};
extern "C" const char* run(int* A,int* ts,int nt,int* ru,int nr,int* req){
 static Layout L;static string result;ostringstream out;
 int N=13+nt,W=(N+63)/64;B full(W,~U(0));if(N%64)full.back()=(U(1)<<(N%64))-1;
 vector<B> edge(N,B(W)),co(N,B(W));vector<int> id(8192,-1),label(N);array<vector<int>,13> nb;
 for(int k=0;k<nt;k++){id[ts[k]]=13+k;label[13+k]=13+ts[k];}
 unordered_map<int,pair<vector<int>,B>> groups;int last=-1;
 for(int k=0;k<nr;k++){int u=ru[4*k],x=ru[4*k+1],y=ru[4*k+2],z=ru[4*k+3];
  if(last!=u){groups.clear();last=u;}
  for(int h:{x,y})if(!groups.count(h)){auto &g=groups[h];g.second.assign(W,0);int f=8191^u;
   for(int s=f;;s=(s-1)&f){int i=id[h|s];if(i>=0){g.first.push_back(i);setb(g.second,i);}if(!s)break;}}
  auto &M=z?edge:co;auto &b=groups[y].second;for(int i:groups[x].first)for(int w=0;w<W;w++)M[i][w]|=b[w];
 }
 for(int i=13;i<N;i++){
  for(int w=0;w<W;w++){co[i][w]=full[w]&~(co[i][w]&edge[i][w]);edge[i][w]=full[w]&~edge[i][w];}
  edge[i][0]=(edge[i][0]&~U(8191))|unsigned(ts[i-13]);setb(edge[i],i);setb(co[i],i);
 }
 for(int i=0;i<13;i++){label[i]=i;for(int v=0;v<13;v++)if(v==i||(A[i]>>v&1)){setb(edge[i],v);nb[i].push_back(v);}
  for(int j=13;j<N;j++)if(ts[j-13]>>i&1)setb(edge[i],j);}
 array<vector<int>,7> targets;array<int,7> rr,root;
 for(int h=0;h<7;h++){C c,d;copy(req+6*h,req+6*h+5,c.begin());root[h]=L.idx[code(c)];rr[h]=req[6*h+5];
  vector<char> seen(L.rows.size());function<void(int)> f=[&](int j){if(j==5){C g=d;sort(g.begin(),g.end());int r=L.idx[code(g)];if(!seen[r]++){targets[h].push_back(r);}return;}
   for(int v:nb[c[j]]){d[j]=v;f(j+1);}};f(0);}
 B allowed=full;vector<B> upper;int phase=0;
 while(true){Pool p;vector<int>S;int nc=L.rows.size();
  for(int j=0;j<nc;j++){B b=allowed;if(phase){for(int w=0;w<W;w++)b[w]&=upper[j][w];}
   else for(int v:L.rows[j])for(int w=0;w<W;w++)b[w]&=~edge[v][w];S.push_back(p.put(move(b)));}
  upper.clear();unordered_map<int,int> rc;vector<vector<int>> hist,reach;
  while(true){vector<int> R;for(int s:S){auto it=rc.find(s);if(it==rc.end()){B b(W);
     each(*p.a[s],[&](int i){for(int w=0;w<W;w++)b[w]|=edge[i][w];});it=rc.emplace(s,p.put(move(b))).first;}
    R.push_back(it->second);}
   hist.push_back(S);reach.push_back(R);
   for(auto &ls:L.links){vector<int>T;T.reserve(ls.size());for(auto &l:ls){int z=-1;for(int x:nb[l.v]){int i=R[l.g[x]];z=z<0?i:p.meet(z,i);}T.push_back(z);}R.swap(T);}
   for(int i=0;i<nc;i++)R[i]=p.meet(R[i],S[i]);if(S==R)break;S.swap(R);}
  long long total=0;for(int s:S)total+=wt(*p.a[s]);
  int lost=0;for(int h=0;h<7;h++)if(!has(*p.a[S[root[h]]],rr[h]))lost|=1<<h;
  out<<"F "<<phase<<" "<<wt(allowed)-13<<" "<<hist.size()-1<<" "<<total<<" "<<lost<<"\n";
  if(lost){ // Save the final loss move. Earlier deletions can be replayed by rank.
   int h=__builtin_ctz(lost),j=0;while(has(*p.a[hist[j][root[h]]],rr[h]))j++;
   out<<"L "<<h<<" "<<j;
   if(j){int d=-1;for(int g:targets[h])if(!has(*p.a[reach[j-1][g]],rr[h])){d=g;break;}
    if(d<0)throw logic_error("loss move");for(int x:L.rows[d])out<<" "<<x;}
   out<<"\n";break;}
  struct Dom{int h,d,s,size;};vector<Dom> dom;unordered_map<int,int> used;
  for(int h=0;h<7;h++){int e=p.put(edge[rr[h]]);
   for(int d:targets[h]){int s=p.meet(S[d],e);auto &b=*p.a[s];if((b[0]&8191)||used.count(s))continue;
    int sz=wt(b);if(!sz)throw logic_error("empty domain at winning state");used[s]=1;dom.push_back({h,d,s,sz});}}
  stable_sort(dom.begin(),dom.end(),[](auto &a,auto &b){return a.size<b.size;});
  B rem=allowed;int removed=0;
  for(auto &d:dom){B possible(W);auto &b=*p.a[d.s];each(b,[&](int i){for(int w=0;w<W;w++)possible[w]|=co[i][w];});
   B dead(W);for(int w=0;w<W;w++){dead[w]=rem[w]&~possible[w];rem[w]&=possible[w];}
   int k=wt(dead);if(!k)continue;removed+=k;out<<"E "<<d.h;for(int v:L.rows[d.d])out<<" "<<v;
   out<<" :";each(dead,[&](int i){out<<" "<<label[i]-13;});out<<"\n";}
  if(!removed)break;
  allowed=move(rem);upper.reserve(nc);for(int s:S)upper.push_back(*p.a[s]);phase++;
 }
 result=out.str();return result.c_str();
}
'''
(work/"game.cpp").write_text(cpp)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-fPIC","-shared",str(work/"game.cpp"),"-o",str(work/"game.so")],check=True)
run=ct.CDLL(str(work/"game.so")).run
ip=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
run.argtypes=[ip,ip,ct.c_int,ip,ct.c_int,ip];run.restype=ct.c_char_p
def arr(x):return np.ascontiguousarray(x,dtype=np.int32)
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def mask(s):
    k=0
    for v in s:k|=1<<v
    return k
pairs=list(combinations(range(5),2))
def seed(m):
    A=[0]*12
    for i,j in ([(i,i+1) for i in range(6)]+[(i,i+7) for i in range(5)]+[(6,i+7) for i in range(5)]
                +[(7+x,7+y) for b,(x,y) in enumerate(pairs) if m>>b&1]):
        A[i]|=1<<j;A[j]|=1<<i
    return A
def orbit(m):
    w=[6,11,10,9,8,7];A=seed(m)
    if not all(A[7]>>i&1 for i in w[:-1]):return (m,)
    h=sum(1<<j for j,(x,y) in enumerate(pairs) if A[w[x]]>>w[y]&1)
    return tuple(sorted({m,h}))
def extend(A,t):return [a|(((t>>i)&1)<<len(A)) for i,a in enumerate(A)]+[t]
def pieces(A,U):
    end=0
    for i in bits(U):
        d=(A[i]&U).bit_count()
        if d>2:return ()
        if d<2:end|=1<<i
    f=[]
    while U:
        if not (end&U):return ()
        x=next(bits(end&U));p=[]
        while True:
            p.append(x);U^=1<<x;q=A[x]&U
            if not q:break
            x=next(bits(q))
        f.append(tuple(p))
    return f
def ori(p):return (p,) if len(p)==1 else (p,p[::-1])
def check(A,p):
    return len(p)==len(set(p))==8 and all(bool(A[p[i]]>>p[j]&1)==(j==i+1) for i in range(8) for j in range(i+1,8))
def one(A):
    n=len(A);full=(1<<n)-1;bad=[None]*(full+1)
    for s in combinations(range(n),7):
        U=mask(s);f=pieces(A,U)
        if len(f)==1:rs=[(1<<p[-1],p+(n,)) for p in ori(f[0])]
        elif len(f)==2:rs=[((1<<p[-1])|(1<<q[0]),p+(n,)+q) for p in ori(f[0]) for q in ori(f[1])]
        else:continue
        for x,p in rs:
            h=full^U
            while True:
                bad[x|h]=p
                if not h:break
                h=(h-1)&(full^U)
    return bad
def tworules(A):
    n=len(A)
    for s in combinations(range(n),6):
        U=mask(s);f=pieces(A,U);l=len(f)
        if not 1<=l<=3:continue
        seen=set()
        for pp in permutations(f):
            for oriented in product(*map(ori,pp)):
                for g in range(l+1):
                    for h in range(g,l+1):
                        if any(j!=g and j!=h for j in range(1,l)):continue
                        p=[]
                        for i in range(l+1):
                            if i==g:p.append(n)
                            if i==h:p.append(n+1)
                            if i<l:p.extend(oriented[i])
                        k=p.index(n);j=p.index(n+1)
                        x=mask(p[v] for v in (k-1,k+1) if 0<=v<8 and p[v]<n)
                        y=mask(p[v] for v in (j-1,j+1) if 0<=v<8 and p[v]<n)
                        z=int(j==k+1);rule=(U,x,y,z)
                        if rule not in seen:
                            assert check(extend(extend(A,x),y|(z<<n)),p)
                            seen.add(rule);yield rule,tuple(p)
required=[(tuple(range(5)),6)]+[(tuple(j for j in range(6) if j!=i),7+i) for i in range(5)]
def branch(A):
    bad=one(A);F=np.array([p is None for p in bad],dtype=np.int32);n=len(A)
    for i in range(n):
        k=1<<i;f=F.reshape(-1,2*k);f[:,k:]+=f[:,:k]
    nb=[v|1<<i for i,v in enumerate(A)];guard=[0]*(1<<n)
    for s in range(1,len(guard)):
        b=s&-s;guard[s]=guard[s^b]|nb[b.bit_length()-1]
    best=None
    for C,r in required:
        for mv in product(*(tuple(bits(nb[i])) for i in C)):
            V=mask(mv);f=((1<<n)-1)^V
            if nb[r]&~guard[V]:continue
            key=(int(F[f]-F[f&~(1<<r)]),r,tuple(sorted(mv)),C,mv)
            if best is None or key<best:best=key
    ct,r,D,C,mv=best;ts=[];rej={}
    for t,p in enumerate(bad):
        if t>>r&1 and not t&mask(D):
            if p is None:ts.append(t)
            else:assert check(extend(A,t),p);rej[t]=p
    assert len(ts)==ct
    return C,r,mv,D,ts,rej

reps=[m for m in live if m==min(orbit(m))]
assert len(reps)==93
# Prefer tests which can settle two labels at once. Stop only between seeds.
order=sorted(reps,key=lambda m:(-len(orbit(m)),m))
closed=[];surv=[];examples=0;br=[0,0];phist={}
for m in order:
    if time.monotonic()-start>242:break
    b=branch(seed(m));alllose=True;summary=[]
    for t in b[4]:
        A=extend(seed(m),t);single=one(A);ts=[v for v,p in enumerate(single) if p is None]
        rr=list(tworules(A));req=arr([list(c)+[r] for c,r in required+[(b[3],12)]])
        text=run(arr(A),arr(ts),len(ts),arr([u for u,p in rr]),len(rr),req).decode()
        F=[tuple(map(int,l.split()[1:])) for l in text.splitlines() if l.startswith("F ")]
        lose=bool(F[-1][-1]);alllose &= lose;br[int(lose)]+=1
        phist[len(F)]=phist.get(len(F),0)+1
        L=[l for l in text.splitlines() if l.startswith("L ")]
        summary.append((t,F[0][-1],F[-1],L))
        if lose:
            import gzip
            cert=dict(root=b,branch=t,game=text,single=sorted({p for p in single if p is not None}),pair=[p for u,p in rr])
            with gzip.open(work/f"m{m}t{t}.gz","wt") as f:json.dump(cert,f,separators=(",",":"))
    (closed if alllose else surv).extend(orbit(m))
    if (alllose and examples<4) or m in (31,47,63,1023):
        print("MASK",m,"root C,r,move",b[:3],"branches (t,baseline lost-bitset,final F=(phase,types,strict rounds,states,lost bits),loss)",summary,flush=True)
        if alllose:examples+=1
    if (len(closed)+len(surv))%10< len(orbit(m)):print("progress",m,len(closed),len(surv),round(time.monotonic()-start,1),flush=True)
print("new closures vs independent turn-4 union",sorted(closed))
print("surviving labels in this run",sorted(surv))
print("untested representatives",[m for m in order if m not in closed and m not in surv])
print("branch surviving/losing",br,"number of FP solves per branch",phist,"sec",round(time.monotonic()-start,1),flush=True)
```
