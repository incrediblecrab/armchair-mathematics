```python
import time, tempfile, subprocess, hashlib, math, struct
from pathlib import Path
from collections import Counter
from fractions import Fraction
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr

start = time.monotonic()
w = Path(tempfile.mkdtemp(prefix="pairlaws-", dir=".")).resolve()
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;using M=unsigned;using G=array<uint16_t,16>;
int pc(M a){return __builtin_popcount(a);}int ix(M a){return __builtin_ctz(a);}
int pop(U a){return __builtin_popcountll(a);}int lo(U a){return __builtin_ctzll(a);}
M b(int i){return 1u<<i;}
void edge(G&g,int i,int j){g[i]|=b(j);g[j]|=b(i);}
struct K{U x,y;bool operator==(K z)const{return x==z.x&&y==z.y;}};
struct Hash{size_t operator()(K a)const{U x=a.x+0x9e3779b97f4a7c15ull*(1+a.y);
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;return x^(x>>31);}};
struct P{M c[16];int n;};
void can(const G&g,P p,M t,K&best){
 M q[17]={t};int end=1;
 for(int h=0;h<end;h++)for(int i=0;i<p.n;i++){
  M a=p.c[i];if(!(a&(a-1)))continue;M gr[4]{},s[4];int k=0,large=0;
  for(M z=a;z;z&=z-1)gr[pc(g[ix(z)]&q[h])]|=z&-z;
  for(M z:gr)if(z){s[k]=z;if(k&&pc(z)>pc(s[large]))large=k;k++;}
  if(k==1)continue;move_backward(p.c+i+1,p.c+p.n,p.c+p.n+k-1);
  for(int j=0;j<k;j++){p.c[i+j]=s[j];if(j!=large)q[end++]=s[j];}p.n+=k-1;i+=k-1;
 }
 int sz=17,tg=-1;for(int i=0;i<p.n;i++){int v=pc(p.c[i]);if(v>1&&v<sz){sz=v;tg=i;}}
 if(tg<0){int pos[16];K a{0,0};for(int i=0;i<p.n;i++)pos[ix(p.c[i])]=i;
  for(int i=0;i<p.n;i++){int v=ix(p.c[i]);
   for(M z=g[v]&(b(v)-1);z;z&=z-1){int j=pos[ix(z)],m=max(i,j),e=m*(m-1)/2+min(i,j);
    (e<64?a.x:a.y)|=U(1)<<(e%64);}}
  if(a.y<best.y||(a.y==best.y&&a.x<best.x))best=a;return;}
 M cell=p.c[tg],used=0;
 for(M z=cell;z;z&=z-1){M v=z&-z;bool twin=false;
  for(M s=used;s;s&=s-1){M u=s&-s;if(!((g[ix(u)]^g[ix(v)])&~(v|u))){twin=true;break;}}
  if(twin)continue;used|=v;P f=p;move_backward(f.c+tg+1,f.c+f.n,f.c+f.n+1);
  f.n++;f.c[tg]=v;f.c[tg+1]=cell^v;can(g,f,v,best);
 }
}
K key(const G&g,int n){P p{};p.n=1;p.c[0]=b(n)-1;K k{~U(0),~U(0)};can(g,p,p.c[0],k);return k;}
unordered_set<K,Hash> poscache,negcache,seen;
bool planar(G g,int n){
 M live=b(n)-1;for(bool change=true;change;){change=false;
  for(M s=live;s;s&=s-1){int v=ix(s);M a=g[v];if(pc(a)>2)continue;
   for(M z=a;z;z&=z-1)g[ix(z)]&=~b(v);
   if(pc(a)==2)edge(g,ix(a),ix(a&(a-1)));live^=b(v);change=true;}}
 int d=pc(live);if(d<=4)return true;G c{};int idx[16],vs[16],nb[16][3],rev[48],k=0;
 for(M s=live;s;s&=s-1){idx[ix(s)]=k;vs[k++]=ix(s);}
 for(int i=0;i<d;i++){int j=0;for(M z=g[vs[i]];z;z&=z-1){int u=idx[ix(z)];nb[i][j++]=u;c[i]|=b(u);}}
 K code=key(c,d);if(poscache.count(code))return true;if(negcache.count(code))return false;
 for(int i=0;i<d;i++)for(int j=0;j<3;j++){int u=nb[i][j],a=0;while(nb[u][a]!=i)a++;rev[3*i+j]=3*u+a;}
 for(M rot=0;rot<b(d);rot+=2){U darts=(U(1)<<(3*d))-1;int faces=0;
  while(darts){int e=lo(darts),first=e;faces++;
   do{darts^=U(1)<<e;int a=rev[e],u=a/3;e=3*u+(a%3+1+int((rot>>u)&1))%3;}while(e!=first);}
  if(faces==2+d/2){poscache.insert(code);return true;}}
 negcache.insert(code);return false;
}
vector<G>L[17];int n;
void put(G g,bool safe){if(seen.insert(key(g,n)).second&&(safe||planar(g,n)))L[n].push_back(g);}
pair<M,M> prof(const G&g,int k){M a=0,l=0;for(int i=0;i<k;i++){int d=pc(g[i]);if(d<3)a|=b(i);if(d==1)l|=b(i);}return {a,l};}
void generate(){L[1].push_back(G{});for(n=2;n<=16;n++){seen.clear();
 for(auto&g:L[n-1]){auto[p,l]=prof(g,n-1);
  for(M z=p;z;z&=z-1){G h=g;edge(h,n-1,ix(z));put(h,true);}
  if(pc(l)<=2)for(M z=p;z;z&=z-1){int v=ix(z);for(M y=(z&(z-1))&~g[v];y;y&=y-1){
   int u=ix(y);if(l&~(b(u)|b(v)))continue;G h=g;edge(h,n-1,v);edge(h,n-1,u);put(h,false);}}
  if(!l&&pc(p)==3&&!(n%2)){bool ok=true;G h=g;for(M z=p;z;z&=z-1){
   if(g[ix(z)]&p)ok=false;edge(h,n-1,ix(z));}if(ok)put(h,false);}
 }
 for(int i=2;i<=n-1-i;i++){int j=n-1-i;
  for(size_t x=0;x<L[i].size();x++){const G&g=L[i][x];auto[p,l]=prof(g,i);
   if(pc(l)>1||!p)continue;if(l)p=l;
   for(size_t y=(i==j?x:0);y<L[j].size();y++){const G&h=L[j][y];auto[q,m]=prof(h,j);
    if(pc(m)>1||!q)continue;if(m)q=m;G f=g;for(int z=0;z<j;z++)f[i+z]=h[z]<<i;
    for(M a=p;a;a&=a-1)for(M e=q;e;e&=e-1){G t=f;edge(t,n-1,ix(a));edge(t,n-1,i+ix(e));put(t,true);}
   }}}
 if(n>=14&&L[n].size()!=size_t(n==14?75345:n==15?270711:1003690))abort();
}}
using D=array<U,16>;
U allow[2][56]{},rep[64]{};int nxt[64][56],mv[56],id[256],rankv[16],budget,attempt;
M adj[16],pr[16];uint8_t cert[16];M seed;
M rand32(){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
void init(){
 int k=0;for(int x=0;x<256;x++)if(pc(x)==3){id[x]=k;mv[k++]=x;}
 for(int j=0;j<56;j++)for(int i=0;i<56;i++){
  int s=pc(mv[i]&mv[j]);if(!s)allow[0][j]|=U(1)<<i;if(s==1||s==2)allow[1][j]|=U(1)<<i;}
 vector<vector<int>> states{{7,56,192}};map<vector<int>,int> reg{{states[0],0}};
 for(int t=0;t<int(states.size());t++)for(int j=0;j<56;j++){
  bool ok=true;vector<int> f;for(int gr:states[t]){
   int take=gr&mv[j],omit=gr^take;if(omit&&(omit&-omit)<take)ok=false;
   if(take)f.push_back(take);if(omit)f.push_back(omit);}
  if(!ok)continue;sort(f.begin(),f.end());auto[it,fresh]=reg.emplace(f,states.size());
  if(fresh)states.push_back(f);if(states.size()>64)abort();rep[t]|=U(1)<<j;nxt[t][j]=it->second;}
}
bool dfs(const D&d,M r,int st){
 if(!r)return true;if(--budget<0)return false;int u=-1,best=1000000;U opts=0;
 for(M a=r;a;a&=a-1){int v=ix(a);U cs=d[v]&rep[st];if(!cs)return false;
  int score=attempt?4096*pop(cs)-rankv[v]-16*pc(adj[v]&r):128*pop(cs)-rankv[v];
  if(score<best){best=score;opts=cs;u=v;}}
 M rest=r^b(u),e=rest&adj[u],p=rest&pr[u];
 int shift=attempt?(rand32()%56):0;
 while(opts&&budget>=0){U z=opts&(~U(0)<<shift);int j=lo(z?z:opts);opts^=U(1)<<j;D f=d;bool good=true;
  for(M a=e;a;a&=a-1)if(!(f[ix(a)]&=allow[0][j])){good=false;break;}if(!good)continue;
  for(M a=p;a;a&=a-1)if(!(f[ix(a)]&=allow[1][j])){good=false;break;}
  if(good&&dfs(f,rest,nxt[st][j])){cert[u]=mv[j];return true;}}
 return false;
}
bool eight(const G&g,int att,int lim){
 attempt=att;budget=lim;M ports=prof(g,n).first;
 seed=413+att;for(int i=0;i<n;i++)seed=seed*1664525u+g[i]+1013904223u;if(!seed)seed=1;
 int a=-1,u=0,v=0;
 for(int i=0;i<n;i++){adj[i]=g[i];pr[i]=(ports&b(i))?ports&~(b(i)|adj[i]):0;
  rankv[i]=pc(pr[i])+5*pc(adj[i]);if(att)rankv[i]=16*rankv[i]+int(rand32()%160);}
 for(int i=0;i<n;i++)for(M z=adj[i]&(b(i)-1);z;z&=z-1){
  int j=ix(z),s=rankv[i]+rankv[j]+(att?int(rand32()%257):0);if(s>a){a=s;u=i;v=j;}}
 D d;d.fill((U(1)<<56)-1);
 for(int i=0;i<n;i++)for(int h:{u,v}){int j=h==u?id[7]:id[56];
  if(adj[h]&b(i))d[i]&=allow[0][j];else if(pr[h]&b(i))d[i]&=allow[1][j];}
 cert[u]=7;cert[v]=56;
 if(!dfs(d,(b(n)-1)^b(u)^b(v),0))return false;
 for(int i=0;i<n;i++){
  if(pc(cert[i])!=3)abort();for(int j=0;j<i;j++){int s=pc(cert[i]&cert[j]);
   if((g[i]&b(j))?s!=0:((ports&b(i))&&(ports&b(j))&&(s<1||s>2)))abort();}}
 return true;
}
int main(){
 auto start=chrono::steady_clock::now();generate();init();
 for(n=15;n<=16;n++){
  int ct[7]{},exhausted=0,unsettled=0,hist[17]{};
  ofstream m("miss"+to_string(n),ios::binary);
  for(auto&g:L[n]){
   int k=0,limits[]={350,500,1300,2800,8000,16000};
   for(;k<6;k++){if(eight(g,k,limits[k])){ct[k]++;break;}
    if(budget>=0){k=6;exhausted++;break;}}
   if(k==6){if(budget<0)unsettled++;m.write((const char*)g.data(),32);hist[pc(prof(g,n).first)]++;}
  }
  if(!m)abort();cout<<n<<" successive eight passes:";for(int k=0;k<6;k++)cout<<" "<<ct[k];
  cout<<"; residual: "<<exhausted<<" exhausted, "<<unsettled<<" budget misses; by ports:";
  for(int i=0;i<=n;i++)cout<<" "<<hist[i];cout<<"; seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
}
'''
(w/"run.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","run.cpp","-o","run"],cwd=w,check=True)
subprocess.run(["./run"],cwd=w,check=True,timeout=195)

def law(adj):
    n=len(adj)
    sets=[0]
    for v,a in enumerate(adj):
        sets += [s | (1<<v) for s in sets if not (a&s)]
    S=np.array(sets,dtype=np.int32)
    pairs=[(u,v) for u,v in combinations(range(n),2)
           if max(adj[u].bit_count(),adj[v].bit_count())<3 and not adj[u]&(1<<v)]
    X=((S[None,:]>>np.arange(n)[:,None])&1).astype(np.int8)
    E=np.vstack((np.ones(len(S),dtype=np.int8),X))
    P=np.array([X[u]*X[v] for u,v in pairs],dtype=np.int8).reshape(len(pairs),len(S))
    T=np.vstack((E,P))
    ne=n+1
    eq=[8]+[3]*n;ub=[2]*len(P)+[-1]*len(P)
    def verify(J,z,d):
        if d<=0 or any(c<=0 for c in z):return
        for row,t in zip(E[:,J],eq):
            if sum(c for v,c in zip(row,z) if v)!=d*t:return
        for row in P[:,J]:
            a=sum(c for v,c in zip(row,z) if v)
            if not d<=a<=2*d:return
        return 8*d,[(int(S[j]),c) for j,c in zip(J,z)]
    def reconstruct(J,x):
        for bound in (1000,10000000):
            q=[Fraction(float(v)).limit_denominator(bound) for v in x]
            d=math.lcm(*(v.denominator for v in q))
            z=[int(v*d) for v in q]
            ans=verify(J,z,d)
            if ans:return ans
        vals=P[:,J]@x
        tight=np.flatnonzero(np.minimum(abs(vals-1),abs(vals-2))<1e-6)
        H=np.vstack((E[:,J],P[tight][:,J]))
        rhs=np.array(eq+[int(round(vals[i])) for i in tight],dtype=int)
        _,R,piv=qr(H.T.astype(float),mode="economic",pivoting=True)
        s=len(J)
        if R.shape[1]<s or R.shape[0]<s or abs(R[s-1,s-1])<1e-10:return
        import sympy as sp
        from sympy.polys.matrices import DomainMatrix
        rows=piv[:s];A=DomainMatrix.from_Matrix(sp.Matrix(H[rows].tolist())).to_field()
        B=DomainMatrix.from_Matrix(sp.Matrix(rhs[rows].tolist())).convert_to(A.domain)
        num,den=A.solve_den(B)
        q=[Fraction(int(x.p),int(x.q))/Fraction(str(den)) for x in num.to_Matrix()]
        d=math.lcm(*(v.denominator for v in q))
        return verify(J,[int(v*d) for v in q],d)
    # Restrict first to columns close to the required expected size. A miss
    # here does not classify the full polytope.
    size=X.sum(0)
    restricted=np.flatnonzero((size>=n*3//8)&(size<=(3*n+7)//8+1))
    for phase,C in enumerate((restricted,np.arange(len(S)))):
        K=np.vstack((P[:,C],-P[:,C])) if pairs else None
        sol=linprog(np.zeros(len(C)),A_eq=E[:,C],b_eq=eq,A_ub=K,
                    b_ub=ub if pairs else None,method="highs-ds")
        if sol.success:
            for tol in (1e-9,1e-13):
                k=np.flatnonzero(sol.x>tol)
                cert=reconstruct(C[k],sol.x[k])
                if cert:return "exact",cert
        elif phase and sol.status==2:
            return "full-LP-infeasible-needs-dual",None
    return "unreconstructed",None

old=[
 [70,9,17,34,36,24,8321,320,640,3328,4608,4608,19456,64,4096],
 [38,9,17,18,12,65,160,832,1152,1152,2816,5120,10240,20480,40960,16384],
 [70,9,17,34,36,2072,385,576,1088,1152,768,4128,10240,20480,40960,16384],
 [262,9,17,8226,68,136,144,96,1537,2304,4352,4608,3072,16392,40960,16384],
 [262,9,17,32802,68,136,144,96,1537,2304,4352,8704,17408,18432,12288,8]]
for a in old:
    s,c=law(a)
    print("Previously unreconstructed",len(a),s,"denominator",c[0] if c else None,flush=True)
files={n:(w/f"miss{n}").read_bytes() for n in (15,16)}
rows={n:list(struct.iter_unpack("=16H",files[n])) for n in files}
for n in rows:print("Residual stream",n,len(rows[n]),hashlib.sha256(files[n]).hexdigest())
# Interleave orders; indices below are after the multi-start filter.
counts=Counter()
last={}
seen_example=set()
i=0
while i<max(map(len,rows.values())) and time.monotonic()-start<281:
    for n in (15,16):
        if i>=len(rows[n]):continue
        g=rows[n][i][:n]
        s,c=law(g);counts[n,s]+=1;last[n]=i
        if not c:
            print("REVISIT",n,i,g,s,flush=True)
        elif n not in seen_example:
            seen_example.add(n)
            print("Example residual",n,i,g,c,flush=True)
    i+=1
print("Rational-LP results",sorted(counts.items()),"inclusive prefix ends",last,
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
