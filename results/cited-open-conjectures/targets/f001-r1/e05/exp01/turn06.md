```python
from pathlib import Path
from itertools import product
from fractions import Fraction
import subprocess, tempfile

# C++ performs bounded, checked integer arithmetic in the inner loops.
# Python reconstructs the unbounded positive and negative Schur subtotals.
src = r'''
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
using U=uint64_t;
using I=int64_t;
using T=__uint128_t;
constexpr int H=17,N=1<<H,D=67;
int pc[N],wt[N],posi[N],off[18][301];
vector<int> masks[18];
struct E{int s,t;};
vector<E> he[18][16];
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
string dec(T v){
 if(!v)return "0";
 string s;while(v){s.push_back(char('0'+v%10));v/=10;}
 reverse(s.begin(),s.end());return s;
}
void init(){
 for(int i=1;i<N;i++){pc[i]=pc[i&(i-1)]+1;wt[i]=wt[i&(i-1)]+__builtin_ctz(i);}
 for(int i=0;i<N;i++)masks[pc[i]].push_back(i);
 for(int c=0;c<=H;c++){
  auto &v=masks[c];sort(v.begin(),v.end(),[](int a,int b){return wt[a]!=wt[b]?wt[a]<wt[b]:a<b;});
  int j=0;for(int s=0;s<=300;s++){while(j<int(v.size())&&wt[v[j]]<s)j++;off[c][s]=j;}
  for(j=0;j<int(v.size());j++)posi[v[j]]=j;
  for(j=0;j<int(v.size());j++)for(int b=0;b<16;b++)
   if(((v[j]>>b)&3)==1)he[c][b].push_back({j,posi[v[j]+(1<<b)]});
 }
}
int idx(int c,int s){return off[c][min(300,max(0,s))];}
struct R{int a=0,b=0;size_t p=0;};
struct Layout{
 vector<R> rows;size_t len=0;
 Layout(int rank,int s,int t,int fixed):rows(N){
  int must=(1<<fixed)-1;
  for(int m=must;m<N;m++)if((m&must)==must&&pc[m]<=rank){
   int c=rank-pc[m],k=wt[m]+17*c;
   int a=idx(c,s-k),b=idx(c,t-k+1);
   rows[m]={a,b,len};len+=b-a;
  }
 }
 size_t index(U bits)const{
  auto r=rows[bits&(N-1)];int j=posi[bits>>H];
  assert(r.a<=j&&j<r.b);return r.p+j-r.a;
 }
};
struct V:Layout{
 vector<T>x;
 V(int s,int t,int fixed):Layout(12,s,t,fixed),x(len){}
 T& at(int m,int j){auto r=rows[m];return x[r.p+j-r.a];}
};
inline void add(T&a,T b){if(__builtin_add_overflow(a,b,&a))abort();}
V step(V const& in,int sum,int d,int f){
 V mid(sum,sum+d,f),out(sum+d,sum+d,f);
 for(int m=0;m<N;m++){
  auto r=in.rows[m];if(r.a<r.b)copy_n(&in.x[r.p],r.b-r.a,&mid.at(m,r.a));
 }
 int must=(1<<f)-1;
 for(int bit=f;bit<16;bit++)for(int m=must;m<N;m++)if((m&must)==must&&((m>>bit)&3)==1){
  int z=m+(1<<bit);auto a=mid.rows[m],c=mid.rows[z];int j=max(a.a,c.a),e=min(a.b,c.b);
  if(j<e){auto*p=&mid.at(m,j),*q=&mid.at(z,j);for(int i=0;i<e-j;i++)add(q[i],p[i]);}
 }
 for(int m=must;m<N;m++)if((m&must)==must&&(m>>16)){
  int z=m^(1<<16);auto a=mid.rows[m],b=mid.rows[z];
  if(a.a==a.b||b.a==b.b)continue;
  auto &v=masks[12-pc[m]];
  for(int j=a.a;j<a.b;j++)if(!(v[j]&1)){
   int l=posi[v[j]|1];if(b.a<=l&&l<b.b)add(mid.at(z,l),mid.at(m,j));
  }
 }
 for(int m=must;m<N;m++)if((m&must)==must){
  auto a=mid.rows[m],b=out.rows[m];if(b.a==b.b)continue;
  T*p=&mid.x[a.p];int c=12-pc[m],last=idx(c,sum+d-wt[m]-17*c);
  for(int bit=0;bit<16;bit++){
   auto &v=he[c][bit];auto it=lower_bound(v.begin(),v.end(),a.a,[](E e,int j){return e.s<j;});
   for(;it!=v.end()&&it->s<last;it++)add(p[it->t-a.a],p[it->s-a.a]);
  }
  copy_n(&mid.at(m,b.a),b.b-b.a,&out.x[b.p]);
 }
 return out;
}
struct Row{U key;int lo=D,hi=-1;array<I,D>a{};};
struct Shape{int ix,lo,n;size_t p;};
vector<Shape> shapes;
vector<I> coeff;
I maxabs=1;
void schur(){
 vector<Row> old(1);old[0].key=1;old[0].lo=old[0].hi=0;old[0].a[0]=1;
 for(int d=1;d<=11;d++){
  double start=now();int m=d+1,s=3*m*d/2;
  Layout lay(m,s,s,0);vector<int> ix(lay.len,-1);
  vector<Row> v;v.reserve(min<size_t>(lay.len,d==11?4050000:old.size()*6+10));
  vector<vector<int>> valid(1<<(d-1));
  for(int e=0;e<1<<(d-1);e++)for(int b=0;b<1<<d;b++)
   if(!(e & b & ~(b>>1)))valid[e].push_back(b);
  // For fixed q and target the inserted site is known. At most C(d,q)
  // choices of old sites can have moved, even before cancellations.
  assert(maxabs<=(numeric_limits<I>::max()>>d));
  for(auto &r:old){
   U x=r.key,eq=x&(x>>1);
#ifdef __BMI2__
   int e=_pext_u64(eq,x);
#else
   int e=0,ii=0;U site[12];
   for(U y=x;y;y&=y-1,ii++){site[ii]=y&-y;if(site[ii]&eq)e|=1<<ii;}
   U dep[2048]={};for(int b=1;b<1<<d;b++)dep[b]=dep[b&(b-1)]+site[__builtin_ctz(b)];
#endif
   for(int b:valid[e]){
    int q=pc[b],top=3*d-q;
#ifdef __BMI2__
    U y=x+_pdep_u64(b,x);
#else
    U y=x+dep[b];
#endif
    U h=U(1)<<top;if(y&h)continue;
    U key=y|h;int &i=ix[lay.index(key)];
    if(i<0){i=v.size();v.emplace_back();v.back().key=key;}
    auto &out=v[i];out.lo=min(out.lo,r.lo+q);out.hi=max(out.hi,r.hi+q);
    I* dst=&out.a[q];
    if(__builtin_parityll(y>>(top+1)))for(int j=r.lo;j<=r.hi;j++)dst[j]-=r.a[j];
    else for(int j=r.lo;j<=r.hi;j++)dst[j]+=r.a[j];
   }
  }
  maxabs=0;size_t neg=0,nr=0,nc=0;
  for(auto &r:v){
   while(r.lo<=r.hi&&!r.a[r.lo])r.lo++;
   while(r.hi>=r.lo&&!r.a[r.hi])r.hi--;
   if(r.lo>r.hi)continue;
   nr++;nc+=r.hi-r.lo+1;
   for(int k=r.lo;k<=r.hi;k++){maxabs=max(maxabs,abs(r.a[k]));neg+=r.a[k]<0;}
  }
  if(m==11)assert(neg==330001&&nr==716542);
  if(m==12){
   shapes.reserve(nr);coeff.reserve(nc);
   for(size_t j=0;j<ix.size();j++)if(ix[j]>=0){
    auto &r=v[ix[j]];if(r.lo>r.hi)continue;
    shapes.push_back({int(j),r.lo,r.hi-r.lo+1,coeff.size()});
    coeff.insert(coeff.end(),r.a.begin()+r.lo,r.a.begin()+r.hi+1);
   }
  }else{
   v.erase(remove_if(v.begin(),v.end(),[](auto&r){return r.lo>r.hi;}),v.end());old.swap(v);
  }
  if(m>=10)cerr<<"Schur rank="<<m<<" rows="<<nr<<" negative="<<neg<<" maxabs="<<maxabs<<" sec="<<now()-start<<endl;
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init();schur();
 // Bounds each unsigned limb subtotal by (2^64-1)^2, with no wraparound.
 assert(T(shapes.size())*U(maxabs)<(T(1)<<64));
 int a[12];
 while(cin>>a[0]){
  for(int i=1;i<12;i++)if(!(cin>>a[i]))abort();
  int s=66;V v(s,s,12);v.at((1<<12)-1,0)=1;
  for(int j=0;j<12;j++){v=step(v,s,a[j],11-j);s+=a[j];}
  assert(s==198);
  T acc[2][D][2]={};
  for(auto h:shapes){
   T w=v.x[h.ix];U l=w,u=w>>64;
   for(int j=0;j<h.n;j++){
    I c=coeff[h.p+j];auto &z=acc[c<0][h.lo+j];U f=abs(c);
    z[0]+=T(l)*f;z[1]+=T(u)*f;
   }
  }
  for(int k=0;k<D;k++)for(int i=0;i<2;i++)for(int j=0;j<2;j++)cout<<dec(acc[i][k][j])<<' ';
  cout<<endl;
 }
}
'''
def parts(n, cap):
    if not n:
        yield ()
    for v in range(min(n, cap), 0, -1):
        for rest in parts(n-v, v):
            yield (v,)+rest

targets = []
for m in range(5):
    for plus, minus in product(parts(m,m), repeat=2):
        a = tuple([11+j for j in plus]+[11]*(12-len(plus)-len(minus))+
                  [11-j for j in reversed(minus)])
        targets.append((m,plus,minus,a))
assert len(set(a for _,_,_,a in targets)) == 40
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"main.cpp").write_text(src)
    subprocess.run(["g++","-w","-O3","-std=c++17","-march=native","main.cpp","-o","run"],cwd=p,check=True)
    (p/"input").write_text("".join(" ".join(map(str,a))+"\n" for _,_,_,a in targets))
    seen={}
    counts=[0,0,0]
    best=(Fraction(0),)
    with (p/"input").open() as f, subprocess.Popen(["./run"],cwd=p,stdin=f,stdout=subprocess.PIPE,text=True) as proc:
        for m,plus,minus,a in targets:
            line=proc.stdout.readline()
            if not line:
                raise RuntimeError(f"runner ended at {a}, exit={proc.wait()}")
            v=list(map(int,line.split()))
            assert len(v)==268
            P=[l+(u<<64) for l,u in zip(v[0::4],v[1::4])]
            Q=[l+(u<<64) for l,u in zip(v[2::4],v[3::4])]
            net=tuple(p-q for p,q in zip(P,Q))
            assert sum(net[::2])==sum(net[1::2]) and net[-1]==int(m==0)
            rev=tuple(22-x for x in reversed(a))
            if rev in seen:
                assert seen[rev]==(P,Q)
            seen[a]=(P,Q)
            if not m:
                assert net[0]==32834193098697741359313
                print("CENTER k=0..66:",*net,flush=True)
            for k,z in enumerate(net):
                counts[(z>0)-(z<0)+1]+=1
                if z<0:
                    print("NEGATIVE alpha=",a,"k=",k,"P=",P[k],"Q=",Q[k],"net=",z,flush=True)
            k=max((i for i in range(67) if P[i]),key=lambda i:Fraction(Q[i],P[i]))
            rec=(Fraction(Q[k],P[k]),a,k,Q[k],P[k])
            if rec[0]>best[0]: best=rec
            print("mass",m,"plus",plus,"minus",minus,"zero degrees",[i for i,z in enumerate(net) if not z],
                  "min positive",min(z for z in net if z>0),"max Q/P at",k,"Q",Q[k],"P",P[k],flush=True)
        assert not proc.stdout.read() and proc.wait()==0
    print("counts (negative,zero,positive)",counts,"global max cancellation",best)
```
