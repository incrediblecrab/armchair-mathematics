```python
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from itertools import product
from math import gcd
import base64, zlib, struct, shutil, subprocess, resource
from sympy import factorint, ZZ
from sympy.polys.galoistools import gf_irreducible_p
from sympy.combinatorics import Permutation, PermutationGroup

start = monotonic()
# The two verified coset permutations from turn 5, in their original order.
packed = b"""c-jrq2SbQa7>42dv=k{TWY0oo%HCvTWUp)?B70<K6e`NdDl2>Mk?cLPE3!iN-dmnu@SX3uuh(FS6`8Qb4sgJcY-A?~Imtx<3Q~yt6s8D8DMoQhP!bnh$&C%}l%p~pcv6L`RHHgIs7WnqQ-^%ir5^QZKm{7omb|p1JsoI4N3zg~&UB$GrSPR2-RVJ3dSQ<nz3D?={OCt!`ZEB31~Lc>rqYUFrZJrv%p`<RteM4Z<`BkMoCqfZALf#kc|;P$d={{fMMSfhAuM4j%P7Ngf*3;#v8-Si<!Qu9ylBdP4$zp<3}rZR9Apa<IYc~%N#F=aS;Gd(a*X3l<^(6%$SO{;htpJIFwHr`S<Z2u3ydRxi(Fy~mr3LbSGmS@Zg7(}Z08lPdCESXagWu!;Vthd%>>@_k`Ihx5+Ctq2cLMr9X`{HU3?*(wS46px7kV>o4C(+evraX?sAKk?Bo}_Sx-gQ@tZ$1ArH<x=PwU=!3Z+ISQ%?$V*=SsDw)h9T4QVWvW+L$nSU5F9t-mrOOwn<lC-zA`es%sdoAju+IdvaSyl5(Mk&3yj3l^8PFWc!uf`R%1oBcvn|f(WcfF#i-tR3r%~idn`uXUqHMB!6X))3epzR8)junAgewem*)N70B1*0U#K|Qjo)>v&CBuC@5(*SiTq?IOX-+F4$M=M6DPN+1+X{B{qp@XD$Q?H(?v`LnFNaSXz+oJWB>5sQ-Ut4XqOPlSH<}gW_EmaNKD_Q$=33gJPptiN8E1MQhlAk)V?<s%D5||<(zN+D(MyYBLteW?wB0{SBsa#umdZ^}UvinFfLU^p5({&$_s{c%$pG)cs*?Xxg`ymyTrSy+3<f?AMUpD{hCjLq5BI)}sNg2}dOAbHj$__~8HCe=*lAo`VbzTyT3D-SDOW`-&%^B5<m7hzx-$dPxrE!%_KV3y{iMuG5)@G?J+L;*XJR#?{=A*9ii*CjP8}nPzd+CDXC3Bv<yur%+2X&$UZv"""
vals = struct.unpack("<532H", zlib.decompress(base64.b85decode(packed)))
jgens = [vals[:266], vals[266:]]
J = PermutationGroup([Permutation(list(g)) for g in jgens])
assert J.order() == 175560
jb = []
while J.order() > 1:
    pt = min(max(J.orbits(), key=len))
    jb.append(pt)
    J = J.stabilizer(pt)
print("J1 faithful base:", jb, flush=True)

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;using U=uint64_t;using W=uint16_t;
struct Hash{size_t operator()(V const& a)const{U h=1469598103934665603ULL;
 for(int x:a)h=(h^(x+1))*1099511628211ULL;return h;}};
int n,d,t,b,tick;
V B,lookup,gens,iv,ord,stamp,cap;
unordered_map<U,int> sparse;
vector<W>P,images;
vector<V>cg,sg;
unordered_map<V,int,Hash> owner;
vector<vector<const V*>> orb;
int get(U k){
 if(!lookup.empty())return lookup[k];auto it=sparse.find(k);
 return it==sparse.end()?-1:it->second;
}
void put(U k,int id){if(lookup.empty())sparse.emplace(k,id);else lookup[k]=id;}
int mul(int x,int y){
 const W* a=P.data()+size_t(x)*d;const W* z=images.data()+size_t(y)*b;
 U k=0;for(int j=0;j<b;j++)k=k*d+a[z[j]];return get(k);
}
int pt(int x,int j){return P[size_t(x)*d+j];}
void init(){
 cin>>n>>d>>t>>b;assert(n>1&&d<65536&&b>0);
 B.resize(b);for(int& j:B)cin>>j;
 vector<V> gs(t,V(d));for(auto& g:gs){V seen(d);for(int& j:g){cin>>j;assert(0<=j&&j<d&&!seen[j]++);}}
 U space=1;for(int i=0;i<b;i++){assert(space<=UINT64_MAX/d);space*=d;}
 if(space<=21000000)lookup.assign(space,-1);else sparse.reserve(n);
 P.resize(size_t(n)*d);images.resize(size_t(n)*b);
 U ek=0;for(int j=0;j<d;j++)P[j]=j;
 for(int j=0;j<b;j++){images[j]=B[j];ek=ek*d+B[j];}
 put(ek,0);int count=1;
 for(int i=0;i<count;i++)for(auto& g:gs){
  U k=0;for(int j=0;j<b;j++)k=k*d+g[images[size_t(i)*b+j]];
  int id=get(k);
  if(id<0){id=count++;assert(id<n);put(k,id);
   for(int j=0;j<b;j++)images[size_t(id)*b+j]=g[images[size_t(i)*b+j]];
   for(int j=0;j<d;j++)P[size_t(id)*d+j]=g[pt(i,j)];}
  if(i==0)gens.push_back(id);
 }
 assert(count==n);
 iv.resize(n);ord.resize(n);V invperm(d);
 for(int x=0;x<n;x++){
  for(int j=0;j<d;j++)invperm[pt(x,j)]=j;
  U k=0;for(int j:B)k=k*d+invperm[j];iv[x]=get(k);assert(iv[x]>=0&&mul(x,iv[x])==0);
  int y=x,m=1;while(y){y=mul(y,x);m++;}ord[x]=m;
 }
 for(int s:gens){V f(n);for(int x=0;x<n;x++)f[x]=mul(mul(s,x),iv[s]);cg.push_back(move(f));}
 stamp.resize(n);
}
void add(V h,V ss){
 sort(h.begin(),h.end());int i=orb.size();auto a=owner.emplace(move(h),i);if(!a.second)return;
 orb.push_back({&a.first->first});sg.push_back(move(ss));auto& o=orb.back();
 for(size_t j=0;j<o.size();j++)for(auto& f:cg){V k;k.reserve(o[j]->size());
  for(int x:*o[j])k.push_back(f[x]);sort(k.begin(),k.end());auto z=owner.emplace(move(k),i);
  if(z.second)o.push_back(&z.first->first);else assert(z.first->second==i);}
}
V extend(V const& h,V ss,int x,int lim){
 ++tick;for(int a:h)stamp[a]=tick;V out=h,q={0};ss.push_back(x);
 for(size_t j=0;j<q.size();j++)for(int s:ss){int z=mul(q[j],s);if(stamp[z]==tick)continue;
  if(out.size()+h.size()>(size_t)lim)return {};q.push_back(z);
  for(int a:h){int u=mul(a,z);stamp[u]=tick;out.push_back(u);}}
 return out;
}
int divisor(V ss,int lim){
 int m=1;
 for(int j:B){V tr(d,-1),q={j},next;tr[j]=0;
  for(size_t k=0;k<q.size();k++)for(int s:ss){int v=q[k],w=pt(s,v),a=mul(s,tr[v]);
   if(tr[w]<0){q.push_back(w);tr[w]=a;}
   else if(a!=tr[w])next.push_back(mul(iv[tr[w]],a));}
  m*=int(q.size());if(m>lim||next.empty())break;
  // Any subset of Schreier generators generates a subgroup of the stabilizer.
  auto rank=[](unsigned x){x^=x>>16;x*=0x7feb352dU;x^=x>>15;return x;};
  sort(next.begin(),next.end(),[&](int x,int y){return rank(x)<rank(y);});
  next.erase(unique(next.begin(),next.end()),next.end());if(next.size()>5)next.resize(5);
  ss=move(next);
 }return m;
}
void complete(){
 int f=2*n,deg=1;for(;deg<=n;deg++){f/=gcd(f,deg);if(f==1&&n%deg==0)break;}
 V divs;for(int k=1;k<=n;k++)if(n%k==0)divs.push_back(k);
 cap.resize(n+1);for(int a:divs)for(int k:divs)if(k<=n/deg&&k%a==0)cap[a]=k;
 V whole(n);iota(whole.begin(),whole.end(),0);add({0},{});add(whole,gens);
 for(size_t i=0;i<orb.size();i++){
  if(i==1)continue;const V& h=*orb[i][0];V ss=sg[i],inside(n);
  for(int a:h)inside[a]=1;
  vector<V> maps;
  for(int s:ss){V l(n),r(n);for(int y=0;y<n;y++){l[y]=mul(s,y);r[y]=mul(y,s);}
   maps.push_back(move(l));maps.push_back(move(r));}
  V normal=h,ng=ss,inN=inside;
  for(int y=1;y<n&&normal.size()*orb[i].size()<(size_t)n;y++)if(!inN[y]){
   bool ok=true;for(int s:ss)if(!inside[mul(mul(y,s),iv[y])]){ok=false;break;}if(!ok)continue;
   V m(n);for(int z=0;z<n;z++)m[z]=mul(mul(y,z),iv[y]);maps.push_back(move(m));
   normal=extend(normal,ng,y,n);ng.push_back(y);for(int z:normal)inN[z]=1;
  }
  assert(normal.size()*orb[i].size()==(size_t)n);
  V seen=inside,q;
  for(int x=0;x<n;x++)if(!seen[x]){
   q.clear();q.push_back(x);seen[x]=1;
   for(size_t j=0;j<q.size();j++){int y=q[j],z=iv[y];if(!seen[z]){q.push_back(z);seen[z]=1;}
    for(auto& m:maps){z=m[y];if(!seen[z]){q.push_back(z);seen[z]=1;}}}
   int step=lcm(int(h.size()),ord[x]);
   for(int s:ss)step=lcm(step,ord[mul(s,x)]);
   int lim=cap[step];if(lim<=int(h.size()))continue;
   V s=ss;s.push_back(x);
   if(lim>=1500){step=lcm(step,divisor(s,lim));assert(n%step==0);lim=cap[step];}
   if(lim>int(h.size())){V k=extend(h,ss,x,lim);if(!k.empty())add(move(k),move(s));}
  }
 }
}
void marks(){
 int r=orb.size(),total=0,cc=0;V sz(r),diag(r),actual(r),w(r);vector<V>M(r,V(r));
 for(int i=0;i<r;i++){sz[i]=orb[i][0]->size();int m=sz[i]*orb[i].size();assert(n%m==0);diag[i]=n/m;}
 for(int i=0;i<r;i++){
  for(auto h:orb[i]){++tick;for(int a:*h)stamp[a]=tick;
   for(int c=0;c<r;c++)if(sz[i]%sz[c]==0){bool ok=true;
    for(int s:sg[c])if(stamp[s]!=tick){ok=false;break;}if(ok)M[i][c]+=diag[i];}}
  assert(M[i][i]==diag[i]&&M[i][0]==n/sz[i]);
 }
 for(int x=0;x<n;x++){int y=0;V c;do{c.push_back(y);y=mul(y,x);}while(y);
  sort(c.begin(),c.end());actual[owner.at(c)]++;}
 for(int c=0;c<r;c++)if(actual[c]){int k=sz[c],phi=0;for(int j=1;j<=k;j++)phi+=gcd(k,j)==1;
  long long a=1LL*phi*n,b=1LL*k*M[c][c];assert(a%b==0&&actual[c]==a/b);
  total+=w[c]=a/b;cc++;}
 assert(total==n);
 vector<pair<int,int>> res;
 for(int i=0;i<r;i++){long long burn=0;for(int c=0;c<r;c++)burn+=1LL*M[i][c]*w[c];assert(burn==n);
  if(i==1)continue;bool maximal=true;for(int j=0;j<r;j++)if(j!=1&&j!=i&&M[j][i])maximal=false;
  if(maximal){int D=0;for(int c=0;c<r;c++)if(!M[i][c])D+=w[c];res.emplace_back(D,i);}}
 sort(res.begin(),res.end());cout<<"order="<<n<<" rows="<<r<<" cyclic="<<cc<<" unrestricted="<<total<<" maximal="<<res.size();
 for(auto [D,i]:res){long long gap=325LL*D-89LL*n;int g=gcd(D,n);
  if(n==175560||D==res.front().first||gap<=0){
   cout<<"\n H#"<<i<<" index="<<n/sz[i]<<" D="<<D<<" delta="<<D/g<<"/"<<n/g<<" gap="<<gap;
   if(D==res.front().first||gap<=0){cout<<" missed(class,order,diagonal,weight)=";
    for(int c=0;c<r;c++)if(w[c]&&!M[i][c])cout<<" ("<<c<<","<<sz[c]<<","<<diag[c]<<","<<w[c]<<")";}
   if(gap<=0){cout<<" stabilizer_generator_images=";for(int s:sg[i]){cout<<" [";for(int j=0;j<d;j++)cout<<pt(s,j)<<",";cout<<"]";}}
  }
 }cout<<"\n";
}
int main(){init();complete();marks();}
'''

def psl(q):
    ((p,e),) = factorint(q).items()
    if e == 1:
        add = [[(i+j)%p for j in range(p)] for i in range(p)]
        mul = [[i*j%p for j in range(p)] for i in range(p)]
    else:
        mod = next(list(reversed(c)) for c in product(range(p),repeat=e)
                   if c[-1] and gf_irreducible_p([1,*c],p,ZZ))
        digits = [[i//p**j%p for j in range(e)] for i in range(q)]
        def pack(w):
            return sum(c%p*p**j for j,c in enumerate(w[:e]))
        def times(x,y):
            w = [0]*(2*e-1)
            for i,a in enumerate(x):
                for j,b in enumerate(y):
                    w[i+j] += a*b
            for i in range(len(w)-1,e-1,-1):
                for j,c in enumerate(mod):
                    w[i-e+j] -= w[i]*c
            return pack(w)
        add = [[pack([a+b for a,b in zip(x,y)]) for y in digits] for x in digits]
        mul = [[times(x,y) for y in digits] for x in digits]
    neg = [a.index(0) for a in add]
    inv = [None]+[a.index(1) for a in mul[1:]]
    def primitive(a):
        s,b = set(),1
        while b not in s:
            s.add(b)
            b = mul[a][b]
        return len(s)==q-1
    t = next(a for a in range(1,q) if primitive(a))
    return q*(q*q-1)//gcd(2,q-1), [q,0,1], [
        [add[i][1] for i in range(q)] + [q],
        [q]+[neg[inv[i]] for i in range(1,q)]+[0],
        mul[mul[t][t]] + [q]]

def limit_memory():
    _,hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = 740 * 1024**2
    resource.setrlimit(resource.RLIMIT_AS,(cap if hard<0 else min(cap,hard),hard))

with TemporaryDirectory(prefix="marks-exact-") as tmp:
    exe = Path(tmp)/"sweep"
    subprocess.run([shutil.which("c++"), "-O3","-std=c++17","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True,timeout=30)
    def run(name, data, limit):
        n,B,gs = data
        s = f"{n} {len(gs[0])} {len(gs)} {len(B)}\n"+" ".join(map(str,B))+"\n"
        s += "\n".join(" ".join(map(str,g)) for g in gs)
        left = 282 - (monotonic()-start)
        if left <= 0:
            return False
        t = monotonic()
        try:
            r = subprocess.run([str(exe)],input=s,text=True,capture_output=True,
                               timeout=min(limit,left),preexec_fn=limit_memory)
            print(name, f"{monotonic()-t:.2f}s", r.stdout if r.returncode==0
                  else f"INCOMPLETE exit {r.returncode}: {r.stderr[:300]}", flush=True)
        except subprocess.TimeoutExpired:
            print(name, "INCOMPLETE timeout", flush=True)
        return True

    run("J1",(175560,jb,jgens),55)
    qs = (32,37,41,43,47,49,53,59,61,67,71,73,79,64,81,83,89,97)
    for q in sorted(qs,key=lambda q:q*(q*q-1)//gcd(2,q-1)):
        if not run(f"PSL(2,{q})",psl(q),35):
            break
```
