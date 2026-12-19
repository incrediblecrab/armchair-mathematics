```python
# Check the proper deletions needed for the induction at (7,9) and (8,8),
# without assuming the smaller-size results in the research log.
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time
import numpy as np

skeleton_src=r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;using V=vector<int>;using P=vector<V>;
int ct(int x){return __builtin_popcount((unsigned)x);}
V canonical(const V&L,P c,const V&tw){
 for(;;){vector<uint64_t>ty;
  for(int e:L){uint64_t t=0;for(auto&a:c){int k=0;for(int u:a)k+=e>>u&1;t=t*16+k;}ty.push_back(t);}
  P q;for(auto&a:c){if(a.size()==1){q.push_back(a);continue;}map<vector<uint64_t>,V> g;
   for(int u:a){vector<uint64_t>s;for(unsigned i=0;i<L.size();i++)if(L[i]>>u&1)s.push_back(ty[i]);
    sort(s.begin(),s.end());g[s].push_back(u);}for(auto&x:g)q.push_back(x.second);}
  if(q.size()==c.size())break;c.swap(q);}
 int t=-1;for(unsigned i=0;i<c.size();i++){bool split=false;
  for(int u:c[i])if(!(tw[c[i][0]]>>u&1))split=true;
  if(split&&(t<0||c[i].size()<c[t].size()))t=i;}
 if(t<0){V ord,out;for(auto&a:c)ord.insert(ord.end(),a.begin(),a.end());
  for(int e:L){int f=0;for(unsigned j=0;j<ord.size();j++)f|=((e>>ord[j])&1)<<j;out.push_back(f);}
  sort(out.begin(),out.end());return out;}
 int used=0;V best;bool first=true;for(int u:c[t])if(!(used>>u&1)){
  used|=tw[u];P p=c;p[t].erase(find(p[t].begin(),p[t].end(),u));p.insert(p.begin()+t,V{u});
  V v=canonical(L,p,tw);if(first||v<best)best=v;first=false;}return best;
}
V key(V L,int n,bool marked){
 sort(L.begin(),L.end());P p(1);V tw(n);
 for(int u=0;u<n;u++){if(marked&&u==n-1)p.push_back(V{u});else p[0].push_back(u);tw[u]|=1<<u;
  for(int v=0;v<u;v++){int d=(1<<u)|(1<<v);bool ok=true;
   for(int e:L)if(ct(d&e)==1&&!binary_search(L.begin(),L.end(),d^e)){ok=false;break;}
   if(ok){tw[u]|=1<<v;tw[v]|=1<<u;}}}return canonical(L,p,tw);}
V lines(const V&L,int n){V f=L;for(int i=0;i<n;i++)for(int j=0;j<i;j++){
 int s=(1<<i)|(1<<j);bool ok=true;for(int e:L)if((e&s)==s){ok=false;break;}if(ok)f.push_back(s);}return f;}
void gen(const V&f,int j,int used,int n,bool mark,V&tmp,set<V>&out){
 V l;for(int e:tmp)if(ct(e)>2)l.push_back(e);out.insert(key(l,n+1,mark));
 for(int k=j;k<(int)f.size();k++)if(!(f[k]&used)){
  tmp[k]^=1<<n;gen(f,k+1,used|f[k],n,mark,tmp,out);tmp[k]^=1<<n;}}
set<V> extend(const set<V>&db,int n,bool mark){
 set<V>out;for(auto&l:db){auto f=lines(l,n),tmp=f;gen(f,0,0,n,mark,tmp,out);}return out;}
bool mel(const V&f,int n){
 for(int s=7;s<(1<<n);s++){int m=ct(s);if(m<3)continue;int z=0;bool col=false;
  for(int e:f){int k=ct(e&s);if(k==m){col=true;break;}if(k>=2)z+=3-k;}if(!col&&z<3)return false;}return true;}
int main(){set<V>db{V{}};for(int n=2;n<=9;n++){
 if(n>=3)for(auto&l:extend(db,n,true)){
  int p=1<<n,omax=n==9?6:n==8?7:n==7?8:9;auto f=lines(l,n+1);V d(n);int sec=0;
  for(int e:f)if(!(e&p)){sec++;for(int i=0;i<n;i++)d[i]+=e>>i&1;}
  if(sec<3||*max_element(d.begin(),d.end())>omax-2||!mel(f,n+1))continue;
  cout<<n;for(int e:l)cout<<" "<<e;cout<<"\n";}
 if(n<9)db=extend(db,n,false);}}
'''

packing_src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using V=vector<int>;using R=array<uint64_t,11>;
int pc(int m){return __builtin_popcount((unsigned)m);}
int bit(int m){return __builtin_ctz((unsigned)m);}
struct P{V p,l;};struct Sk{int n,mask;V f,l;vector<P> g;};
Sk readsk(){Sk s;int a,b,c;cin>>s.n>>a>>b>>c;s.mask=(1<<s.n)-1;s.f.resize(a);s.l.resize(b);
 for(int &x:s.f)cin>>x;for(int &x:s.l)cin>>x;
 while(c--){P q;q.p.resize(s.n);q.l.resize(b);for(int&x:q.p)cin>>x;for(int&x:q.l)cin>>x;s.g.push_back(q);}
 return s;}
Sk A,B;int N,univ,p,tid[17][17][17],id;V w,v,cap,occ,allow,held;
vector<pair<int,int>> stab;long long total,weak;
struct GF{array<R,681> piv;array<bool,681> used{};
 bool add(R r){for(int j=10;j>=0;j--)while(r[j]){
  int i=j*64+63-__builtin_clzll(r[j]);if(!i)return false;
  if(!used[i]){used[i]=true;piv[i]=r;return true;}
  for(int t=0;t<=j;t++)r[t]^=piv[i][t];}return true;}};
bool parity(const V&L){GF g;
 for(int e:L){if(pc(e)<3)continue;int i=bit(e),j=bit(e&(e-1)),out=univ^e,h=bit(out);
  for(int aa=e;aa;aa&=aa-1){int a=bit(aa);
   for(int bb=aa&(aa-1);bb;bb&=bb-1){int b=bit(bb);if(a==i&&b==j)continue;
    int uh=tid[i][j][h],vh=tid[a][b][h];
    for(int xx=out&(out-1);xx;xx&=xx-1){int x=bit(xx),u=tid[i][j][x],v=tid[a][b][x];R r{};
     r[0]=(uh<0)^(vh<0)^(u<0)^(v<0);
     for(int t:{abs(uh),abs(vh),abs(u),abs(v)})r[t/64]^=1ULL<<(t%64);
     if(!g.add(r))return false;
    }
   }
  }
 }return true;}
void finish(){
 for(auto [r,b]:stab)for(unsigned k=0;k<v.size();k++){
  int x=A.g[r].p[v[B.g[b].l[k]]];if(x<v[k])return;if(x>v[k])break;}
 total++;V L;for(unsigned i=0;i<A.l.size();i++)L.push_back(A.l[i]|(1<<(A.n+w[i])));
 for(unsigned i=0;i<B.l.size();i++)L.push_back((B.l[i]<<A.n)|(1<<v[i]));
 for(int e:A.f)L.push_back(p|e);for(int e:B.f)L.push_back(p|(e<<A.n));
 sort(L.begin(),L.end(),[](int a,int b){return pc(a)!=pc(b)?pc(a)>pc(b):a<b;});
 if(parity(L)){weak++;cout<<"W "<<id<<" "<<A.n<<" "<<B.n;for(int e:L)cout<<" "<<e;cout<<endl;}
}
void blue(int todo,int seen){
 if(!todo){if(seen==A.mask)finish();return;}
 int bestD=0,bestK=-1,all=seen,low=11;
 for(int jj=todo;jj;jj&=jj-1){int k=bit(jj),dom=allow[k];
  for(int ii=dom;ii;ii&=ii-1){int i=bit(ii);if(held[i]&B.l[k])dom^=1<<i;}
  if(!dom)return;all|=dom;if(pc(dom)<low){bestD=dom;bestK=k;low=pc(dom);}}
 if(all!=A.mask||pc(A.mask^seen)>pc(todo))return;
 for(int ii=bestD;ii;ii&=ii-1){int i=bit(ii);v[bestK]=i;held[i]^=B.l[bestK];
  blue(todo^(1<<bestK),seen|(1<<i));held[i]^=B.l[bestK];}}
void red(int k,int seen,const V&fix){
 if(pc(B.mask^seen)>(int)w.size()-k)return;
 if(k==(int)w.size()){
  stab.clear();
  for(unsigned r=0;r<A.g.size();r++)for(unsigned b=0;b<B.g.size();b++){bool same=true;
   for(unsigned i=0;i<w.size();i++){int h=B.g[b].p[w[A.g[r].l[i]]];if(h<w[i])return;
    if(h>w[i]){same=false;break;}}if(same)stab.emplace_back(r,b);}
  blue((1<<v.size())-1,0);return;
 }
 int skip=0;
 for(int j=0;j<B.n;j++){
  if((skip>>j&1)||(occ[j]&A.l[k])||pc(occ[j]|A.l[k])>cap[j])continue;
  V next;for(int b:fix){int x=B.g[b].p[j];skip|=1<<x;if(x==j)next.push_back(b);}
  V orig=allow;bool ok=true;int all=0;
  for(unsigned h=0;h<B.l.size();h++){if(B.l[h]>>j&1)allow[h]&=~A.l[k];
   if(!allow[h]){ok=false;break;}all|=allow[h];}
  if(ok&&all==A.mask){w[k]=j;occ[j]^=A.l[k];red(k+1,seen|(1<<j),next);occ[j]^=A.l[k];}
  allow.swap(orig);
 }}
int main(){
 int t=0;for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)for(int k=j+1;k<17;k++){++t;
 tid[i][j][k]=tid[j][k][i]=tid[k][i][j]=t;tid[i][k][j]=tid[j][i][k]=tid[k][j][i]=-t;}
 while(cin>>id){A=readsk();B=readsk();N=A.n+B.n+1;univ=(1<<N)-1;p=1<<(N-1);
  w.assign(A.l.size(),0);v.assign(B.l.size(),0);assert(w.size()<31&&v.size()<31);
  occ.assign(B.n,0);cap.assign(B.n,A.n);for(int e:B.l)for(int j=0;j<B.n;j++)cap[j]-=e>>j&1;
  allow.assign(v.size(),A.mask);held.assign(A.n,0);V fix;for(unsigned j=0;j<B.g.size();j++)fix.push_back(j);
  total=weak=0;red(0,0,fix);cout<<"R "<<id<<" "<<total<<" "<<weak<<endl;
 }}
'''

def load(data):
    D=defaultdict(list)
    for row in data.splitlines():
        n,*rr=map(int,row.split())
        fl=list(rr)
        for i,j in combinations(range(n+1),2):
            s=(1<<i)|(1<<j)
            if all(e&s!=s for e in rr):fl.append(s)
        f=tuple(e^(1<<n) for e in fl if e>>n)
        l=tuple(sorted((e for e in fl if not e>>n),key=lambda e:(-e.bit_count(),e)))
        sig=tuple((next(e.bit_count() for e in f if e>>i&1),
                   tuple(sorted(e.bit_count() for e in l if e>>i&1))) for i in range(n))
        D[n].append((f,l,sig))
    return D

@lru_cache(None)
def encoding(sk):
    f,l,sig=sk;n=len(sig)
    groups=[tuple(i for i,s in enumerate(sig) if s==t) for t in sorted(set(sig))]
    aut=[]
    def rel(e,u):return sum(1<<j for i,j in enumerate(u) if e>>i&1)
    for perm in product(*(permutations(t) for t in groups)):
        u=list(range(n))
        for g,im in zip(groups,perm):
            for i,j in zip(g,im):u[i]=j
        if {rel(e,u) for e in f}!=set(f):continue
        L=[rel(e,u) for e in l]
        if set(L)==set(l):aut.append(u+[L.index(e) for e in l])
    return len(l),len(aut)," ".join(map(str,[n,len(f),len(l),len(aut),*f,*l]+sum(aut,[])))

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def compatible(a,b,D):
    groups=[]
    for n,o in ((a,b),(b,a)):
        G=defaultdict(list)
        for t in D[n]:
            f,l,sig=t
            if len(l)<o or max(len(z) for _,z in sig)>o-2:continue
            prof=(tuple(sorted(e.bit_count() for e in f)),tuple(e.bit_count() for e in l))
            G[prof].append(t)
        groups.append(G)
    A,B=groups
    if not A or not B:return []
    U,V=list(A),list(B)
    cases=[(x,y,h) for x in range(a+1) for y in range(b+1) for h in (0,1) if x+y+h>=3]
    rhs=np.array([(comb(x+y+h,2)-3)*C(a,x)*C(b,y) for x,y,h in cases],dtype=np.int64)
    @lru_cache(None)
    def weight(r,s,g):
        ans=[]
        for x,y,h in cases:
            m=x+y+h;v=0
            for i in range(min(r,x)+1):
                for j in range(min(s,y)+1):
                    for k in range(min(g,h)+1):
                        z=i+j+k
                        if z<3:continue
                        v+=(comb(z,2)+z-3-(m if z==m else 0))*C(r,i)*C(a-r,x-i)*C(s,j)*C(b-s,y-j)*C(g,k)*C(1-g,h-k)
            ans.append(v)
        return np.array(ans,dtype=np.int64)
    def table(profiles,flip):
        def w(r,s,g):return weight(s,r,g) if flip else weight(r,s,g)
        return np.array([sum(c*w(z,0,1) for z,c in Counter(f).items())+
                         sum(c*w(z,1,0) for z,c in Counter(l).items()) for f,l in profiles])
    M,N=table(U,False),table(V,True)
    viable=np.add.outer([sum(l) for f,l in U],[sum(l) for f,l in V])<=a*b
    for k,r in enumerate(rhs):viable&=np.add.outer(M[:,k],N[:,k])<=r
    rr=[]
    for i,j in zip(*viable.nonzero()):
        if a==b and i>j:continue
        for ii,t in enumerate(A[U[i]]):
            for jj,v in enumerate(B[V[j]]):
                if a==b and i==j and ii>jj:continue
                rr.append((t,v))
    return rr

with TemporaryDirectory() as td:
    path=Path(td)
    for name,src in (("sk",skeleton_src),("pack",packing_src)):
        (path/(name+".cpp")).write_text(src)
        subprocess.run(["c++","-std=c++17","-O3",name+".cpp","-o",name],cwd=path,check=True)
    D=load(subprocess.check_output([str(path/"sk")],text=True))
    start=time.monotonic()
    jobs=[(a,b) for a in range(3,8) for b in range(a,min(10,comb(a,2)+1))
          if (a,b)!=(7,9)]
    for a,b in jobs:
        pairs=compatible(a,b,D)
        args=[]
        for i,(u,v) in enumerate(pairs):
            x,y=encoding(u),encoding(v)
            if (y[0],-x[1])<(x[0],-y[1]):x,y=y,x
            args.append(f"{i} {x[2]} {y[2]}")
        timeout=max(2,min(110,220-(time.monotonic()-start)))
        try:
            raw=subprocess.run([str(path/"pack")],input="\n".join(args),capture_output=True,
                               text=True,timeout=timeout,check=True).stdout
        except subprocess.TimeoutExpired as e:
            raw=(e.stdout or b"").decode()
        done=total=weak=0
        for row in raw.splitlines():
            if row.startswith("W "):print("parity survivor",row,flush=True)
            else:
                _,idx,q,s=row.split();done+=1;total+=int(q);weak+=int(s)
        print((a,b),"completed/eligible skeleton pairs, packing orbits, parity survivors:",
              done,len(pairs),total,weak,flush=True)
```


