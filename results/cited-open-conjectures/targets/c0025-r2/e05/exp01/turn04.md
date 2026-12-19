```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import resource
import shutil
import subprocess
from sympy.combinatorics import Permutation, PermutationGroup

# Target the remaining maximal embeddings of M22, not just its degree-176 action.
# Also test PSL(3,5), where the point and line stabilizers need not minimize delta.
start = monotonic()
source = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;
using U=uint64_t;
struct Hash {
 size_t operator()(V const& a) const {
  U h=1469598103934665603ULL;
  for(int x:a) h=(h^(x+1))*1099511628211ULL;
  return h;
 }
};
int n,d,t,tick=0;
V base,lookup,gens,inv,ord,stamp;
unordered_map<U,int> sparse;
vector<string> P;
vector<V> conj,sg;
unordered_map<V,int,Hash> owner;
vector<vector<const V*>> orb;
int pt(int g,int j){return (unsigned char)P[g][j];}
int get(U k){return lookup.empty()?sparse.at(k):lookup[k];}
U key(string const& p){U k=0;for(int j:base)k=k*d+(unsigned char)p[j];return k;}
int mul(int a,int b){U k=0;for(int j:base)k=k*d+pt(a,pt(b,j));return get(k);}
void init(){
 cin>>n>>d>>t;assert(n>1&&d>1&&d<256&&t>0);
 string e(d,0);for(int i=0;i<d;i++)e[i]=i;
 vector<string> gs(t,e);
 for(auto &g:gs){V used(d);for(char &c:g){int j;cin>>j;assert(j>=0&&j<d&&!used[j]++);c=j;}}
 {unordered_map<string,int> id;id.reserve(n);P.reserve(n);id.emplace(e,0);P.push_back(e);
 for(int i=0;i<(int)P.size();i++)for(auto &g:gs){string h(d,0);
 for(int j=0;j<d;j++)h[j]=P[i][(unsigned char)g[j]];
 if(id.emplace(h,P.size()).second)P.push_back(h);assert((int)P.size()<=n);}
 assert((int)P.size()==n);for(auto &g:gs)gens.push_back(id.at(g));}
 V rem(n);iota(rem.begin(),rem.end(),0);U space=1;
 while(rem.size()>1){V freq(d);for(int x:rem)for(int j=0;j<d;j++)freq[j]+=(pt(x,j)==j);
 int j=min_element(freq.begin(),freq.end())-freq.begin();base.push_back(j);assert(space<=UINT64_MAX/d);space*=d;
 rem.erase(remove_if(rem.begin(),rem.end(),[&](int x){return pt(x,j)!=j;}),rem.end());}
 if(space<=8000000)lookup.assign(space,-1);
 for(int x=0;x<n;x++){U k=key(P[x]);if(lookup.empty())assert(sparse.emplace(k,x).second);
 else{assert(lookup[k]==-1);lookup[k]=x;}}
 for(int x=0;x<n;x++){string a=e;for(int j=0;j<d;j++)a[pt(x,j)]=j;
 inv.push_back(get(key(a)));assert(mul(x,inv[x])==0);int y=x,k=1;
 while(y){y=mul(y,x);k++;}ord.push_back(k);}
 stamp.resize(n);
 for(int s:gens){V f(n);for(int y=0;y<n;y++)f[y]=mul(mul(s,y),inv[s]);conj.push_back(move(f));}
}
void add(V h,V ss){
 sort(h.begin(),h.end());int i=orb.size();auto a=owner.emplace(move(h),i);if(!a.second)return;
 orb.push_back({&a.first->first});sg.push_back(move(ss));auto &o=orb.back();
 for(int j=0;j<(int)o.size();j++)for(auto &f:conj){V k;k.reserve(o[j]->size());
 for(int x:*o[j])k.push_back(f[x]);sort(k.begin(),k.end());auto b=owner.emplace(move(k),i);
 if(b.second)o.push_back(&b.first->first);else assert(b.first->second==i);}
}
V extend(V const& h,V ss,int x,int cap){
 ++tick;for(int y:h)stamp[y]=tick;V out=h,reps={0};ss.push_back(x);
 for(int j=0;j<(int)reps.size();j++)for(int s:ss){int z=mul(reps[j],s);if(stamp[z]==tick)continue;
 if(out.size()+h.size()>(size_t)cap)return {};reps.push_back(z);
 for(int a:h){int b=mul(a,z);stamp[b]=tick;out.push_back(b);}}return out;
}
// Exact divisor of |<ss>|. Orbit-stabilizer still gives divisibility when we
// retain only some Schreier generators of the point stabilizer at each level.
int divisor(V ss,int cap){
 int b=1;
 for(int j:base){
  V tr(d,-1),q={j},next;tr[j]=0;
  for(int k=0;k<(int)q.size();k++)for(int s:ss){
   int v=q[k],w=pt(s,v),a=mul(s,tr[v]);
   if(tr[w]<0){q.push_back(w);tr[w]=a;}
   else if(a!=tr[w])next.push_back(mul(inv[tr[w]],a));
  }
  b*=q.size();if(b>cap||next.empty())break;
  auto rank=[](unsigned x){x^=x>>16;x*=0x7feb352dU;x^=x>>15;return x;};
  sort(next.begin(),next.end(),[&](int x,int y){return rank(x)<rank(y);});
  next.erase(unique(next.begin(),next.end()),next.end());if(next.size()>6)next.resize(6);
  ss=move(next);
 }
 return b;
}
void sweep(){
 init();int rmd=2*n,deg=1;
 for(;deg<=n;deg++){rmd/=gcd(rmd,deg);if(rmd==1&&n%deg==0)break;}
 // A proper coset action embeds the nonabelian simple group in A_index.
 V possible;for(int k=n/deg;k>=1;k--)if(n%k==0)possible.push_back(k);
 V whole(n);iota(whole.begin(),whole.end(),0);add({0},{});add(whole,gens);
 for(int i=0;i<(int)orb.size();i++){
  if(i==1)continue;auto const &h=*orb[i][0];V ss=sg[i],inside(n);
  for(int a:h)inside[a]=1;
  vector<V> maps;
  for(int s:ss){V l(n),r(n);for(int y=0;y<n;y++){l[y]=mul(s,y);r[y]=mul(y,s);}
   maps.push_back(move(l));maps.push_back(move(r));}
  V normal=h,ng=ss,inN=inside;
  for(int y=1;y<n&&normal.size()*orb[i].size()<(size_t)n;y++)if(!inN[y]){
   bool ok=true;for(int s:ss)if(!inside[mul(mul(y,s),inv[y])]){ok=false;break;}if(!ok)continue;
   V f(n);for(int z=0;z<n;z++)f[z]=mul(mul(y,z),inv[y]);maps.push_back(move(f));
   normal=extend(normal,ng,y,n);ng.push_back(y);for(int z:normal)inN[z]=1;
  }
  assert(normal.size()*orb[i].size()==(size_t)n);
  V seen=inside,q;
  for(int x=0;x<n;x++)if(!seen[x]){
   // Each of these moves preserves the conjugacy class of <H,x>.
   q.clear();q.push_back(x);seen[x]=1;
   for(int j=0;j<(int)q.size();j++){int y=q[j],z=inv[y];if(!seen[z]){q.push_back(z);seen[z]=1;}
    for(auto &f:maps){z=f[y];if(!seen[z]){q.push_back(z);seen[z]=1;}}}
   int step=lcm((int)h.size(),ord[x]);V s=ss;s.push_back(x);
   auto bound=[&](){for(int k:possible){if(k<=(int)h.size())break;if(k%step==0)return k;}return 0;};
   int cap=bound();if(cap>=1500){
    step=lcm(step,divisor(s,cap));assert(n%step==0);cap=bound();
   }
   if(cap){V k=extend(h,ss,x,cap);if(!k.empty())add(move(k),move(s));}
  }
 }
 int r=orb.size();V sizes(r),diag(r),actual(r),w(r);vector<V>M(r,V(r));
 for(int i=0;i<r;i++){sizes[i]=orb[i][0]->size();int m=sizes[i]*orb[i].size();
  assert(n%m==0);diag[i]=n/m;}
 for(int i=0;i<r;i++){
  for(auto h:orb[i]){++tick;for(int x:*h)stamp[x]=tick;
   for(int c=0;c<r;c++)if(sizes[i]%sizes[c]==0){bool ok=true;
    for(int s:sg[c])if(stamp[s]!=tick){ok=false;break;}if(ok)M[i][c]+=diag[i];}}
  assert(M[i][i]==diag[i]&&M[i][0]==n/sizes[i]);
 }
 for(int x=0;x<n;x++){V c;int y=0;do{c.push_back(y);y=mul(y,x);}while(y);
  sort(c.begin(),c.end());actual[owner.at(c)]++;}
 int total=0,cc=0;
 for(int c=0;c<r;c++)if(actual[c]){int k=sizes[c],phi=0;
  for(int j=1;j<=k;j++)phi+=gcd(k,j)==1;long long a=1LL*phi*n,b=1LL*k*M[c][c];
  assert(a%b==0&&a/b==actual[c]);w[c]=a/b;total+=w[c];cc++;}
 assert(total==n);
 vector<pair<int,int>> res;
 for(int i=0;i<r;i++){long long burn=0;for(int c=0;c<r;c++)burn+=1LL*M[i][c]*w[c];
  assert(burn==n);if(i==1)continue;bool maximal=true;
  for(int j=0;j<r;j++)if(j!=1&&j!=i&&M[j][i])maximal=false;
  if(maximal){int D=0;for(int c=0;c<r;c++)if(!M[i][c])D+=w[c];res.emplace_back(D,i);}}
 sort(res.begin(),res.end());
 cout<<"order="<<n<<" rows="<<r<<" cyclic="<<cc<<" unrestricted="<<total<<" maximal="<<res.size()<<"\n";
 for(auto [D,i]:res){int g=gcd(D,n);long long gap=325LL*D-89LL*n;
  cout<<" H#"<<i<<" index="<<n/sizes[i]<<" D="<<D<<" delta="<<D/g<<"/"<<n/g<<" gap="<<gap;
  if(D==res.front().first||gap<=0){cout<<" missed(class,order,diagonal,weight)=";
   for(int c=0;c<r;c++)if(w[c]&&!M[i][c])cout<<" ("<<c<<","<<sizes[c]<<","<<diag[c]<<","<<w[c]<<")";
   if(gap<=0){cout<<" Hgens(zero-based images)=";for(int s:sg[i]){cout<<" [";for(int j=0;j<d;j++)cout<<pt(s,j)<<",";cout<<"]";}}}
  cout<<"\n";
 }
}
int main(){sweep();}
'''
def cycles(n, *cs):
    a = list(range(n))
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            a[i-1] = j-1
    return Permutation(a)

def m22():
    a = cycles(23, tuple(range(1,24)))
    b = cycles(23, (3,17,10,7,9), (4,13,14,19,5), (8,18,11,12,23), (15,20,22,21,16))
    m23 = PermutationGroup([a,b])
    assert m23.order() == 10200960
    h = m23.stabilizer(0)
    assert h.order() == 443520
    gs, sub = [], None
    for g in h.generators:
        if sub is None or not sub.contains(g):
            gs.append(g)
            sub = PermutationGroup(gs)
            if sub.order() == 443520:
                break
    assert sub.order() == 443520
    return 443520, [[g(j)-1 for j in range(1,23)] for g in gs]

def psl35():
    pts = [(0,)*i+(1,)+z for i in range(3) for z in product(range(5),repeat=2-i)]
    def norm(v):
        b = pow(next(a for a in v if a%5), -1, 5)
        return tuple(a*b%5 for a in v)
    return 372000, [[pts.index(norm(f(*v))) for v in pts] for f in
                    (lambda x,y,z:(x+y,y,z),lambda x,y,z:(z,x,y))]

def memory_cap():
    _,hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = 800*1024**2
    resource.setrlimit(resource.RLIMIT_AS,(cap if hard<0 else min(cap,hard),hard))

with TemporaryDirectory(prefix="marks-targets-") as tmp:
    exe = Path(tmp)/"sweep"
    subprocess.run([shutil.which("c++"), "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                   input=source, text=True, check=True, timeout=30)
    for name,build,limit in [("M22",m22,170),("PSL(3,5)",psl35,105)]:
        n,gs = build()
        data = f"{n} {len(gs[0])} {len(gs)}\n" + "\n".join(" ".join(map(str,g)) for g in gs)
        t = monotonic()
        print(name, "starting, generators:", len(gs), flush=True)
        try:
            r = subprocess.run([str(exe)],input=data,text=True,capture_output=True,
                               timeout=min(limit,max(1,284-(t-start))),preexec_fn=memory_cap)
        except subprocess.TimeoutExpired:
            print(name, "INCOMPLETE: timeout", flush=True)
        else:
            print(name, f"{monotonic()-t:.2f}s", r.stdout if r.returncode==0
                  else f"INCOMPLETE: return code {r.returncode}; {r.stderr[:500]}", flush=True)
```
