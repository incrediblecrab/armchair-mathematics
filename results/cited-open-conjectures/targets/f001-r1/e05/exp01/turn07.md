```python
from pathlib import Path
from itertools import product
from time import monotonic
import base64, zlib, tempfile, subprocess

# Independent extraction. For descending numerator exponents e, eliminate
# z=x_m from its alternant divided by the Vandermonde. Subtract z^(e_i-e_{i+1})
# times row i+1 from row i, in ascending row order. After the last column
# is cleared, each surviving entry divided by x-z is
#   (x^a-z^(a-b)*x^b)/(x-z) = sum_{j=b}^{a-1} x^j z^(a-1-j).
# This is exactly the required geometric expansion in z/x. It gives the
# interlacing functional F_alpha(e), independently of the numerator.
#
# Apply the RAW numerator to this functional, starting at rank 12, by
# peeling alternately its largest and smallest lambda entries. No signed
# Schur coefficients, at rank 12 or at any lower rank, are inputs or built.
src = r'''
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
using U=uint64_t;
using I=__int128_t;
using T=__uint128_t;
const int H=17,N=1<<H;
int popc[N],weight[N],pos[N],off[18][301];
vector<int> masks[18],moves[12][1024];
struct Edge{int a,b;};
vector<Edge> hop[18][16];
string dec(I x){
 bool minus=x<0;T y=minus?-T(x):T(x);
 string s;do{s+=char(48+y%10);y/=10;}while(y);
 if(minus)s+='-';reverse(s.begin(),s.end());return s;
}
void init(){
 for(int i=1;i<N;i++){int j=i&(i-1);popc[i]=popc[j]+1;weight[i]=weight[j]+__builtin_ctz(i);}
 for(int i=0;i<N;i++)masks[popc[i]].push_back(i);
 for(int c=0;c<=17;c++){
  auto &v=masks[c];sort(v.begin(),v.end(),[](int a,int b){return make_pair(weight[a],a)<make_pair(weight[b],b);});
  int j=0;for(int s=0;s<=300;s++){while(j<int(v.size())&&weight[v[j]]<s)j++;off[c][s]=j;}
  for(j=0;j<int(v.size());j++)pos[v[j]]=j;
  for(j=0;j<int(v.size());j++)for(int k=0;k<16;k++)
   if(((v[j]>>k)&3)==1)hop[c][k].push_back({j,pos[v[j]+(1<<k)]});
 }
 for(int d=1;d<=11;d++)for(int e=0;e<1<<(d-1);e++)
  for(int b=0;b<1<<d;b++)if(!(e&b&~(b>>1)))moves[d][e].push_back(b);
}
struct Row{int a=0,b=0;size_t p=0;};
struct Layout{
 vector<Row> r;size_t n=0;
 Layout(int rank,int lo,int hi,int fixed):r(N){
  int must=(1<<fixed)-1;
  for(int m=must;m<N;m++)if((m&must)==must&&popc[m]<=rank){
   int c=rank-popc[m],k=weight[m]+17*c;
   int a=off[c][clamp(lo-k,0,300)],b=off[c][clamp(hi-k+1,0,300)];
   r[m]={a,b,n};n+=b-a;
  }
 }
 inline size_t index(U bits)const{
  auto a=r[bits&(N-1)];int j=pos[bits>>H];assert(a.a<=j&&j<a.b);return a.p+j-a.a;
 }
};
struct Fun:Layout{
 vector<I> v;
 Fun(int sum,int hi,int f):Layout(12,sum,hi,f),v(n){}
};
inline void add(I&a,I b){if(__builtin_add_overflow(a,b,&a))abort();}
Fun geometric(Fun const& in,int sum,int d,int f){
 Fun mid(sum,sum+d,f),out(sum+d,sum+d,f);
 for(int m=0;m<N;m++){
  auto r=in.r[m],s=mid.r[m];if(r.b>r.a)copy_n(&in.v[r.p],r.b-r.a,&mid.v[s.p+r.a-s.a]);
 }
 int must=(1<<f)-1;
 for(int k=f;k<16;k++)for(int m=must;m<N;m++)if((m&must)==must&&((m>>k)&3)==1){
  int z=m+(1<<k);auto a=mid.r[m],b=mid.r[z];int j=max(a.a,b.a),e=min(a.b,b.b);
  for(;j<e;j++)add(mid.v[b.p+j-b.a],mid.v[a.p+j-a.a]);
 }
 for(int m=must;m<N;m++)if((m&must)==must&&(m>>16)){
  int z=m^(1<<16);auto a=mid.r[m],b=mid.r[z];if(b.a==b.b)continue;
  for(int j=a.a;j<a.b;j++){int h=masks[12-popc[m]][j];if(h&1)continue;
   int l=pos[h|1];if(b.a<=l&&l<b.b)add(mid.v[b.p+l-b.a],mid.v[a.p+j-a.a]);
  }
 }
 for(int m=must;m<N;m++)if((m&must)==must){
  auto a=mid.r[m],b=out.r[m];if(b.a==b.b)continue;
  int c=12-popc[m],last=off[c][clamp(sum+d-weight[m]-17*c,0,300)];
  for(int k=0;k<16;k++){
   auto &v=hop[c][k];auto it=lower_bound(v.begin(),v.end(),a.a,[](Edge e,int j){return e.a<j;});
   for(;it!=v.end()&&it->a<last;it++)add(mid.v[a.p+it->b-a.a],mid.v[a.p+it->a-a.a]);
  }
  copy_n(&mid.v[a.p+b.a-a.a],b.b-b.a,&out.v[b.p]);
 }
 return out;
}
struct L:Layout{
 vector<U> keys;vector<int> id;
 L(int d):Layout(d,3*d*(d-1)/2,3*d*(d-1)/2,0),id(n,-1){
  int top=3*(d-1);
  for(int m=0;m<N;m++){auto a=r[m];if(a.a==a.b)continue;
   for(int j=a.a;j<a.b;j++){
    U x=m+(U(masks[d-popc[m]][j])<<H);if(x>>(top+1))continue;
    int k=0,s=0;bool ok=true;
    for(U t=x;t;t&=t-1){s+=__builtin_ctzll(t);++k;if(2*s<3*k*(k-1)){ok=false;break;}}
    if(ok){id[a.p+j-a.a]=keys.size();keys.push_back(x);}
   }
  }
 }
};
unique_ptr<L> layers[12];
vector<I> solve(const int*a){
 int s=66;Fun f(s,s,12);f.v[0]=1;
 for(int i=0;i<12;i++){f=geometric(f,s,a[11-i],11-i);s+=a[11-i];}
 assert(s==198);
 vector<I> old=move(f.v);int width=1;
 for(int d=11;d>=1;d--){
  auto &l=*layers[d];int nw=width+d;vector<I> next(l.keys.size()*nw);
  const Layout &high=d==11?static_cast<const Layout&>(f):static_cast<const Layout&>(*layers[d+1]);
  bool first=d%2==1;
  for(size_t i=0;i<l.keys.size();i++){
   U x=l.keys[i];int e=0;
#ifdef __BMI2__
   e=_pext_u64(x&(x>>1),x);
#else
   U site[12],dep[2048]={};int ii=0;
   for(U y=x;y;y&=y-1,ii++){site[ii]=y&-y;if((x>>1)&site[ii])e|=1<<ii;}
   for(int b=1;b<1<<d;b++)dep[b]=dep[b&(b-1)]+site[__builtin_ctz(b)];
#endif
   I* dst=&next[i*nw];
   for(int b:moves[d][e]){
    int q=popc[b];
#ifdef __BMI2__
    U y=x+_pdep_u64(b,x);
#else
    U y=x+dep[b];
#endif
    // Removing the largest variable: choose q right endpoints, insert 3d-q.
    // Removing the smallest: choose q left endpoints, shift old lambda by
    // two, and insert the smallest variable's exponent d-q at the END.
    int ex=first?3*d-q:d-q,shift=first?q:d-q;
    if(!first)y<<=2;
    U h=U(1)<<ex;if(h&y)continue;
    bool odd=__builtin_parityll(first?(y>>(ex+1)):(y&(h-1)));
    size_t j=high.index(y|h);
    if(d!=11){int id=layers[d+1]->id[j];assert(id>=0);j=id;}
    const I* src=&old[j*width];
    if(odd)for(int k=0;k<width;k++){if(__builtin_sub_overflow(dst[k+shift],src[k],&dst[k+shift]))abort();}
    else for(int k=0;k<width;k++)add(dst[k+shift],src[k]);
   }
  }
  width=nw;old.swap(next);
 }
 assert(old.size()==67);return old;
}
int main(){
 init();for(int d=1;d<=11;d++)layers[d]=make_unique<L>(d);
 int a[12];while(cin>>a[0]){
  for(int i=1;i<12;i++)if(!(cin>>a[i]))abort();
  auto v=solve(a);for(I x:v)cout<<dec(x)<<" ";cout<<endl;
 }
}
'''
def parts(n, h):
    if n == 0:
        yield ()
    for i in range(min(n,h),0,-1):
        for r in parts(n-i,i):
            yield (i,)+r

cases=[]
for m in range(5):
    for p,q in product(parts(m,m),repeat=2):
        if p>=q:
            a=tuple([11+i for i in p]+[11]*(12-len(p)-len(q))+[11-i for i in q[::-1]])
            cases.append((m,p,q,a))
assert len(cases)==26
print("REPLAY_SOURCE",base64.b85encode(zlib.compress(src.encode(),9)).decode(),flush=True)
start=monotonic()
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"cert.cpp").write_text(src)
    subprocess.run(["g++","-w","-O3","-std=c++17","-march=native","cert.cpp","-o","cert"],cwd=td,check=True)
    with subprocess.Popen(["./cert"],cwd=td,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
        for i,(m,p,q,a) in enumerate(cases):
            before=monotonic()
            proc.stdin.write(" ".join(map(str,a))+"\n");proc.stdin.flush()
            v=tuple(map(int,proc.stdout.readline().split()))
            assert len(v)==67 and sum(v[::2])==sum(v[1::2]) and v[66]==int(m==0)
            if not m:
                assert v[30]==-18757452859977172637621779
            neg=[(k,z) for k,z in enumerate(v) if z<0]
            print("CASE",i,"plus",p,"minus",q,"negative",neg,"zeros",v.count(0),
                  "seconds",round(monotonic()-before,2),flush=True)
            if monotonic()-start+1.5*(monotonic()-before)>263:
                break
        proc.stdin.close()
        assert proc.wait()==0
```
