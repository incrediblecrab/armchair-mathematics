```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import xor
from math import gcd, prod, isqrt, comb
from fractions import Fraction as F
from collections import Counter
from heapq import heapify, heappush, heappop
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run, Popen, PIPE
from time import monotonic
from hashlib import sha256
import numpy as np

# Scale the rank-one Chabauty + Mordell-Weil sieve of turn 7 to the
# full incidence graph. A height bound is used ONLY to supply known points.
start=monotonic()
cpp=r'''
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
using W=unsigned long long;
using Z=__int128_t;
using H6=array<int,6>;
int ps[]={2,3,5,7,11,13,17,19,23};
int gp[]={7,11,13,17,19,23,29,31,37,41,43};
int md(ll a,int p){int r=a%p;return r<0?r+p:r;}
int pw(int a,int k,int p){int r=1;while(k){if(k&1)r=(ll)r*a%p;a=(ll)a*a%p;k/=2;}return r;}
int chi[44][44],iv[44][44],nc[44][29][44][22];
struct Cand{int a,b;array<unsigned char,11> x;};
vector<Cand> candidates;
void init(){
 for(int p:gp){
  int nu=1;
  for(int t=1;t<p;t++){
   chi[p][t]=pw(t,(p-1)/2,p)==1?1:-1;iv[p][t]=pw(t,p-2,p);
   if(chi[p][t]<0)nu=t;
  }
  for(int h=1;h<=28;h++)for(int x=0;x<p;x++)for(int y=1;y<=p/2;y++)
   nc[p][h][x][y]=chi[p][md((1LL+h*x)*(1+h*x)-(ll)nu*h*h*y*y,p)];
 }
 for(int b=1;b<=112;b++)for(int a=-112;a<=112;a++)if(gcd(abs(a),b)==1){
  Cand c{a,b,{}};
  for(int i=0;i<11;i++){int p=gp[i];c.x[i]=b%p?md((ll)a*iv[p][b%p],p):p;}
  candidates.push_back(c);
 }
}
struct Basis{
 W r[64]={};int dim=0;
 void add(W x){while(x){int k=63-__builtin_clzll(x);if(!r[k]){r[k]=x;dim++;return;}x^=r[k];}}
};
int sc(ll x,int p){
 assert(x);if(!p)return x<0;
 int v=0;while(x%p==0){x/=p;v^=1;}
 if(p==2){int u=md(x,8);return v|(((u-1)/2%2)<<1)|(((u*u-1)/8%2)<<2);}
 return v|((pw(md(x,p),(p-1)/2,p)!=1)<<1);
}
int hil(int a,int b,int p){
 if(!p)return a&b;
 if(p==2)return ((a>>1 & b>>1)^(a & b>>2)^(a>>2 & b))&1;
 return ((a&b&((p-1)/2))^(a & b>>1)^(a>>1 & b))&1;
}
int squarebits(ll z){
 assert(z);int s=z<0;z=abs(z);int j=1;
 for(int p:ps){while(z%p==0){s^=1<<j;z/=p;}j++;}assert(z==1);return s;
}
pair<int,int> rankbd(const H6&H){
 ll c=1,E[5];for(int p:ps){
  int m=0,s=0;for(int j=1;j<=5;j++){int z=H[j],v=0;while(z%p==0){z/=p;v++;}s+=v;m=max(m,v);}
  for(int i=0;i<m+(int)((s-m)%2);i++)c*=p;
 }
 for(int j=0;j<5;j++)E[j]=-c/H[j+1];
 vector<int>S{2};for(int p:ps)if(p!=2){
  bool bad=false;for(int j=0;j<5;j++)for(int i=0;i<j;i++)bad|=(E[i]-E[j])%p==0;
  if(bad)S.push_back(p);
 }
 vector<int>G{-1};for(int p:S)G.push_back(p);
 int m=G.size();Basis rows,img;
 for(ll e:vector<ll>{E[0],E[1],E[2],E[3],E[4],0}){
  int v[5]={},i0=-1,t=0;
  for(int i=0;i<5;i++)if(e==E[i])i0=i;else{v[i]=squarebits(e-E[i]);t^=v[i];}
  if(i0>=0)v[i0]=t;
  W z=0;for(int i=0;i<4;i++)z|=W(v[i])<<(10*i);img.add(z);
 }
 vector<int>places{0};places.insert(places.end(),S.begin(),S.end());
 for(int p:places){
  Basis B;int dim=!p?2:p==2?6:4;
  for(int i=0;i<5;i++){
   W b=0;int t=0;for(int j=0;j<5;j++)if(j!=i){int u=sc(E[i]-E[j],p);t^=u;b|=W(u)<<(3*j);}
   B.add(b|(W(t)<<(3*i)));
  }
  if(p&&B.dim<dim){
   auto probe=[&](ll x){int t=0;W b=0;for(int i=0;i<5;i++){
    if(x==E[i])return;int v=sc(x-E[i],p);t^=v;b|=W(v)<<(3*i);
   }if(!t)B.add(b);};
   for(int x=-12;x<=32&&B.dim<dim;x++)probe(x);
   int depth=0;for(int i=0;i<5;i++)for(int j=0;j<i;j++){
    ll z=E[i]-E[j];int v=0;while(z%p==0){v++;z/=p;}depth=max(v,depth);
   }
   ll pk=1;for(int k=0;k<depth+4&&B.dim<dim;k++,pk*=p)for(ll e:E){
    for(int u=1;u<max(9,2*p+1)&&B.dim<dim;u++)if(u%p){probe(e+pk*u);probe(e-pk*u);}
   }
  }
  assert(B.dim<=dim);
  int tab[8]={};
  for(int v=0;v<8;v++)for(int i=0;i<m;i++)tab[v]|=hil(sc(G[i],p),v,p)<<i;
  for(W b:B.r)if(b){W x=0;for(int j=0;j<4;j++)x|=W(tab[((b>>(3*j))&7)^(b>>12)])<<(j*m);rows.add(x);}
 }
 int ub=4*m-rows.dim-4;assert(ub>=0 && img.dim<=4+ub);return {ub,img.dim};
}

// Cantor arithmetic for the degree-five model y^2=prod(1+h*x).
struct Pol{
 int n=0,a[16]={};
 Pol(){} Pol(initializer_list<int>s){for(int v:s)a[n++]=v;trim();}
 void trim(){while(n&&!a[n-1])--n;}
 bool one()const{return n==1&&a[0]==1;}
};
struct D{Pol a,b;bool O()const{return a.one();}};
D zero(){return {Pol{1},Pol{}};}
W code(const D&d){
 W k=0;for(int i=0;i<3;i++)k=(k<<6)|(i<d.a.n?d.a.a[i]:0);
 for(int i=0;i<2;i++)k=(k<<6)|(i<d.b.n?d.b.a[i]:0);
 return k;
}
struct J{
 int p,idx,N,ex,ord,e[5],val[44],nr[44];Pol f;D P;
 Pol plus(Pol a,const Pol&b,int s=1){
  for(int i=0;i<b.n;i++)a.a[i]=md((i<a.n?a.a[i]:0)+s*b.a[i],p);
  a.n=max(a.n,b.n);a.trim();return a;
 }
 Pol scale(Pol a,int s){for(int i=0;i<a.n;i++)a.a[i]=md(a.a[i]*s,p);a.trim();return a;}
 Pol mul(const Pol&a,const Pol&b){
  Pol t;if(!a.n||!b.n)return t;t.n=a.n+b.n-1;assert(t.n<=16);
  for(int i=0;i<a.n;i++)for(int j=0;j<b.n;j++)t.a[i+j]+=a.a[i]*b.a[j];
  for(int i=0;i<t.n;i++)t.a[i]%=p;t.trim();return t;
 }
 pair<Pol,Pol> div(Pol a,const Pol&b){
  assert(b.n);Pol q;int inv=iv[p][b.a[b.n-1]];q.n=max(0,a.n-b.n+1);
  while(a.n>=b.n){
   int k=a.n-b.n,v=a.a[a.n-1]*inv%p;q.a[k]=v;
   for(int j=0;j<b.n;j++)a.a[j+k]=md(a.a[j+k]-v*b.a[j],p);
   a.trim();
  }
  q.trim();return {q,a};
 }
 Pol exact(const Pol&a,const Pol&b){auto t=div(a,b);assert(!t.second.n);return t.first;}
 tuple<Pol,Pol,Pol> eg(Pol a,Pol b){
  Pol s{1},t,u,v{1};while(b.n){
   auto [q,r]=div(a,b);a=b;b=r;auto w=plus(s,mul(q,t),-1);s=t;t=w;
   w=plus(u,mul(q,v),-1);u=v;v=w;
  }
  int k=iv[p][a.a[a.n-1]];return {scale(a,k),scale(s,k),scale(u,k)};
 }
 D add(const D&A,const D&B){
  if(A.O())return B;if(B.O())return A;
  auto [g,s,t]=eg(A.a,B.a);Pol h=g,w;
  if(!g.one()){
   Pol k;tie(h,k,w)=eg(g,plus(A.b,B.b));s=mul(s,k);t=mul(t,k);
  }
  Pol u=exact(mul(A.a,B.a),mul(h,h));if(u.one())return zero();
  Pol v=plus(mul(mul(s,A.a),B.b),mul(mul(t,B.a),A.b));
  if(w.n)v=plus(v,mul(w,plus(mul(A.b,B.b),f)));
  v=div(exact(v,h),u).second;
  while(u.n>3){u=exact(plus(f,mul(v,v),-1),u);u=scale(u,iv[p][u.a[u.n-1]]);
   v=div(scale(v,p-1),u).second;}
  return {u,v};
 }
 D times(int n,D d){
  D r=zero();while(n){if(n&1)r=add(r,d);n/=2;if(n)d=add(d,d);}return r;
 }
 J(const H6&H,int i):p(gp[i]),idx(i),f{1},P{Pol{0,1},Pol{1}}{
  for(int j=0;j<5;j++){
   int h=H[j+1];e[j]=p-iv[p][h%p];f=mul(f,Pol{1,h%p});
  }
  int n1=p+1,n2=p*p+1+p-5;
  for(int x=0;x<p;x++){
   int a=1;for(int h:H)if(h)a=a*(1+h*x)%p;val[x]=a;nr[x]=chi[p][a];n1+=nr[x];
   for(int b=1;b<=p/2;b++){
    int t=1;for(int h:H)if(h)t*=nc[p][h][x][b];n2+=2*t;
   }
  }
  assert((n1*n1+n2)%2==0);N=(n1*n1+n2)/2-p;assert(N%16==0);
  ex=N/8;ord=ex;int n=ex;
  for(int l=2;l<=n;l++)if(n%l==0){
   while(n%l==0)n/=l;
   while(ord%l==0 && times(ord/l,P).O())ord/=l;
  }
 }
};

// Compute log(ord*P)/p mod p by a two-branch-point residual divisor.
// Its direction, not a choice of Mordell-Weil generator, is needed.
pair<int,int> logdir(const H6&H,J&j){
 int p=j.p,n=j.ord,M=p*p;if(n<5)return {0,0};
 auto inv=[&](int a){return pw(a,p*(p-1)-1,M);};
 int e=md(-inv(H[1]),M),o=md(-inv(H[2]),M);
 int f[6]={1};for(int h:H)if(h)for(int i=5;i;i--)f[i]=(f[i]+h*f[i-1])%M;
 vector<int>y(n),t(n);y[0]=1;int half=(M+1)/2,iv0=inv(e*o%M);
 for(int i=0;i<n;i++){
  if(i){ll s=i<=5?f[i]:0;for(int a=1;a<i;a++)s-=(ll)y[a]*y[i-a];y[i]=md(md(s,M)*half,M);}
  t[i]=md((ll)md(y[i]+(i?(e+o)*t[i-1]:0)-(i>=2?t[i-2]:0),M)*iv0,M);
 }
 int u=(n+4)/2-1,v=n+1-u;
 vector<int>A((v-1)*v),V(v),U(u),piv;
 for(int i=0;i<v-1;i++)for(int k=0;k<v;k++)A[i*v+k]=u+i>=k?t[u+i-k]:0;
 int r=0,freecol=-1;
 for(int k=0;k<v;k++){
  int i=r;while(i<v-1&&A[i*v+k]%p==0)i++;
  if(i==v-1){freecol=k;continue;}
  for(int b=0;b<v;b++)swap(A[r*v+b],A[i*v+b]);
  int s=inv(A[r*v+k]);for(int b=0;b<v;b++)A[r*v+b]=A[r*v+b]*s%M;
  for(i=r+1;i<v-1;i++){s=A[i*v+k];if(s)for(int b=0;b<v;b++)A[i*v+b]=md(A[i*v+b]-s*A[r*v+b],M);}
  piv.push_back(k);r++;
 }
 if(r!=v-1||freecol<0)return {0,0};
 V[freecol]=1;for(int i=r-1;i>=0;i--){
  ll s=0;for(int b=0;b<v;b++)s+=(ll)A[i*v+b]*V[b];V[piv[i]]=md(-s,M);
 }
 for(int i=0;i<n;i++){
  ll s=0;for(int b=0;b<v&&b<=i;b++)s+=(ll)V[b]*t[i-b];
  if(i<u)U[i]=md(-s,M);else assert(s%M==0);
 }
 auto ev=[&](const vector<int>&C,int z){int s=0;for(int i=(int)C.size()-1;i>=0;i--)s=(s*z+C[i])%M;return s;};
 int a=0,b=0;for(auto [z,w]:{pair{e,o},pair{o,e}}){
  int val=ev(V,z),der=md((z-w)*ev(U,z),p);
  if(val%p||!der)return {0,0};int s=val/p*iv[p][der]%p;a+=s;b+=s*z;
 }
 return {a%p,b%p};
}
vector<pair<int,int>> points(const H6&H,const vector<J>&js){
 vector<pair<int,int>>out;
 for(const auto&v:candidates){
  bool ok=true;for(const J&j:js){int x=v.x[j.idx];if(x!=j.p&&j.nr[x]<0){ok=false;break;}}
  if(!ok)continue;Z z=v.b;for(int h:H)if(h)z*=v.b+v.a*h;
  if(z<=0)continue;ll w=(ll)sqrtl((long double)z);
  while((Z)w*w>z)w--;while((Z)(w+1)*(w+1)<=z)w++;
  if((Z)w*w==z)out.emplace_back(v.a,v.b);
 }
 return out;
}
bool certify(const H6&H,int ub,int d2,vector<pair<int,int>>&pts){
 vector<J>js;
 for(int i=0;i<11;i++){
  int p=gp[i];W b=0;for(int h:H)b|=W(1)<<(h%p);if(__builtin_popcountll(b)==6)js.emplace_back(H,i);
 }
 pts=points(H,js);
 int M=d2==4+ub?16:1;
 for(int l:{3,5,7}){
  bool nt=false,prim=false;for(const J&j:js){nt|=j.p!=l&&j.N%l!=0;prim|=j.ex%l==0&&(j.ex/l)%j.ord!=0;}
  if(nt&&(!ub||prim))M*=l;
 }
 vector<int>rem(16*M);iota(rem.begin(),rem.end(),0);
 for(J&j:js){
  int p=j.p,h=j.ex/gcd(j.ex,M),len=j.ord/gcd(j.ord,h);
  assert(M%len==0);
  auto [u,w]=ub?logdir(H,j):pair{0,0};
  int cnt[45]={};cnt[p]=1;for(int e:j.e)cnt[e]++;
  for(auto [a,b]:pts)cnt[b%p?md(a*iv[p][b%p],p):p]+=2;
  unordered_set<W>unsafe;
  auto bad=[&](int x,bool branch){
   if(ub&&!u&&!w)return true;
   bool van=ub && (x==p?u:md(w-u*x,p))==0;
   return cnt[x]<(1+int(van)*(branch?2:1))*(branch?1:2);
  };
  if(bad(p,true))unsafe.insert(code(zero()));
  for(int x=0;x<p;x++)if(j.nr[x]>=0&&bad(x,!j.val[x])){
   int y=0;while(y*y%p!=j.val[x])++y;
   D d=j.times(h,D{Pol{md(-x,p),1},Pol{y}});unsafe.insert(code(d));
   d.b=j.scale(d.b,p-1);unsafe.insert(code(d));
  }
  if(unsafe.empty())return true;
  D t[16];t[0]=zero();for(int i=0;i<4;i++){
   D b={Pol{md(-j.e[i],p),1},Pol{}};
   for(int k=0;k<(1<<i);k++)t[k+(1<<i)]=(h%2)?j.add(t[k],b):zero();
  }
  D step=j.times(h,j.P);vector<D>cyc{zero()};
  for(int i=1;i<len;i++)cyc.push_back(j.add(cyc.back(),step));
  assert(j.add(cyc.back(),step).O());
  vector<char>allow(16*len);int rows=(h%2)?16:1;
  for(int k=0;k<rows;k++)for(int i=0;i<len;i++)allow[k*len+i]=unsafe.count(code(j.add(t[k],cyc[i])));
  int n=0;for(int z:rem)if(allow[(rows==1?0:z/M)*len+(z%M)%len])rem[n++]=z;
  rem.resize(n);if(!n)return true;
 }
 return false;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);init();
 H6 H{};while(cin>>H[1]>>H[2]>>H[3]>>H[4]>>H[5]){
  auto [ub,d]=rankbd(H);vector<pair<int,int>>pts;bool done=false;
  if(ub<=1)done=certify(H,ub,d,pts);
  cout<<ub<<" "<<done;
  for(auto [a,b]:pts)if(a)cout<<" "<<b<<"/"<<a;
  cout<<endl;
 }
}
'''
small=(2,3,5,7,11,13,17,19,23)
@lru_cache(None)
def char(n):
    v=int(n<0);n=abs(n)
    for i,p in enumerate(small,1):
        while n%p==0:v^=1<<i;n//=p
    assert n==1
    return v
def rat(a,b):
    g=gcd(a,b)*(1 if b>0 else -1)
    return a//g,b//g
def model(H):
    best=M=None
    for A in (H,H[::-1]):
        for i in range(6):
            J=A[i:]+A[:i];a,b,c=J[:3];u,v=b-c,b-a
            z=char(u)^char(a-c)^char(v)^reduce(xor,(char(h-c) for h in H if h!=c))
            k=tuple(rat(u*(h-a),v*(h-c)) for h in J[3:])+(z,)
            if best is None or k<best:best,M=k,(u,-u*a,v,-v*c)
    return best,M
def mob(M,z):
    a,b,c,d=M
    if z is None:return F(a,c) if c else None
    return F(a*z+b,c*z+d) if c*z+d else None
def inv(M):
    a,b,c,d=M
    return d,-b,-c,a
def affine(S):
    lo,hi=S[0],S[-1];g=gcd(*(h-lo for h in S))
    K=tuple((h-lo)//g for h in S);R=tuple((hi-h)//g for h in reversed(S))
    return (K,lo,g) if K<=R else (R,hi,-g)
def square(z):
    z=F(z)
    return z>=0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
def hits(a,q):
    return tuple(i for i in range(57) if (z:=a+q*i)>=0 and isqrt(z)**2==z)
def windows(a,q,span):
    return ((a+j*q,q) for j in range(span-56,1))

with TemporaryDirectory(prefix="chab_sieve_") as tmp:
    path=Path(tmp);(path/"worker.cpp").write_text(cpp)
    run(["g++","-O3","-std=c++17",str(path/"worker.cpp"),"-o",str(path/"worker")],check=True)
    mods={};ids={};rep={};raw={}
    for r in combinations(range(1,29),5):
        S=(0,)+r;H,b,d=affine(S)
        if H not in mods:
            key,M=model(H);k=ids.setdefault(key,len(ids));mods[H]=(k,M)
            if k not in rep or (H[-1],H)<(rep[k][-1],rep[k]):rep[k]=H
        raw[S]=(mods[H][0],H,b,d)
    N,K=comb(28,6),len(ids)
    assert (N,K,len(raw))==(376740,48197,98280)
    pm=np.empty((N,7),dtype=np.int32)
    for i,r in enumerate(combinations(range(1,29),6)):
        P=(0,)+r
        pm[i]=[raw[tuple(h-r[0] for h in r)][0]]+[raw[P[:j]+P[j+1:]][0] for j in range(1,7)]
    pm.sort(axis=1)
    distinct=np.ones(pm.shape,dtype=bool);distinct[:,1:]=pm[:,1:]!=pm[:,:-1]
    rr,cc=np.nonzero(distinct);kk=pm[rr,cc]
    adj=rr[np.argsort(kk,kind="stable")].astype(np.int32)
    ptr=np.r_[0,np.cumsum(np.bincount(kk,minlength=K))]
    del rr,cc,kk,distinct,pm
    def incident(k):return adj[ptr[k]:ptr[k+1]]
    remaining=np.ones(N,dtype=bool)
    heap=[(-len(incident(k)),H[-1],H,k) for k,H in rep.items()];heapify(heap)
    complete={};listed={};ranks=Counter();n=0;skips=0
    with Popen([str(path/"worker")],stdin=PIPE,stdout=PIPE,text=True,bufsize=1) as proc:
        while heap and monotonic()-start<257:
            neg,span,H,k=heappop(heap);gain=int(remaining[incident(k)].sum())
            if not gain:skips+=1;continue
            if gain< -neg:heappush(heap,(-gain,span,H,k));continue
            proc.stdin.write(" ".join(map(str,H[1:]))+"\n");proc.stdin.flush()
            ans=proc.stdout.readline().split()
            assert len(ans)>=2,(H,proc.poll())
            ub,done=map(int,ans[:2]);ranks[ub]+=1;n+=1
            if ub<=1:
                extra=[F(*map(int,s.split("/"))) for s in ans[2:]]
                Z={None,*map(F,H),*(-t for t in extra)}
                assert all(square(prod(z-h for h in H)) for z in Z if z is not None)
                listed[k]=frozenset(mob(mods[H][1],z) for z in Z)
                if done:complete[k]=listed[k];remaining[incident(k)]=False
            if n%5000==0:
                print("Processed, complete, covered, marginal:",n,len(complete),N-int(remaining.sum()),gain,flush=True)
        proc.stdin.close()
        assert proc.wait()==0

six={};listed_windows=set();large={};den=Counter();maxden=1
for S,(k,H,b,d) in raw.items():
    if k not in listed:continue
    M=inv(mods[H][1]);ok=[]
    for u in listed[k]:
        z=mob(M,u)
        if z is None:continue
        T=-d*z-b;a,q=T.numerator,T.denominator
        maxden=max(maxden,q)
        if q>10000:
            den[q]+=1
            for w in windows(a,q,S[-1]):
                if w not in large:large[w]=hits(*w)
        if all((t:=a+q*h)>=0 and isqrt(t)**2==t for h in S):
            ok.append((a,q));listed_windows.update(windows(a,q,S[-1]))
    if ok and k in complete:six[S]=ok
realized=set();win7=set()
for S,aps in six.items():
    for a,q in aps:
        for j in range(S[-1]-28,29):
            if j in S:continue
            z=a+j*q
            if z>=0 and isqrt(z)**2==z:
                lo=min(0,j);P=tuple(sorted(t-lo for t in S+(j,)))
                if P[-1]<=28:
                    realized.add(P);win7.update(windows(a+q*lo,q,P[-1]))
bench=hits(1,24)
allw={w:hits(*w) for w in listed_windows|set(large)}
print("Rank-screened classes, no-marginal-gain skips, histogram:",n,skips,sorted(ranks.items()))
print("Complete low-rank lists, partial low-rank lists:",len(complete),len(listed)-len(complete))
print("Certified projective / affine / translated classes:",len(complete),
      sum(k in complete for k,M in mods.values()),sum(v[0] in complete for v in raw.values()))
print("Covered, still unresolved, of which rank-screen eligible (turn 9):",
      N-int(remaining.sum()),int(remaining.sum()),int(remaining.sum())-18759)
print("Genuine certified sextuples / seven-hit patterns / containing seven-hit windows:",len(six),len(realized),len(win7))
print("Max listed finite denominator, q>10000 multiplicities, containing windows:",maxden,sorted(den.items()),len(large))
print("Windows checked, best, benchmark, wins:",len(allw),max(map(len,allw.values()),default=None),
      bench,[(a,q,h) for (a,q),h in sorted(allw.items()) if len(h)>len(bench)])
print("Digest of sorted certified representatives:",sha256(repr(sorted(rep[k] for k in complete)).encode()).hexdigest())
```
