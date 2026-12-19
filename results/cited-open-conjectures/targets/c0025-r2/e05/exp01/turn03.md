```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from random import Random
from time import monotonic
import math
import shutil
import subprocess
import resource

start = monotonic()
tmp = TemporaryDirectory(prefix="marks-run-")
exe = Path.cwd() / "marks-sweep-80e4j97k" / "sweep"

# Self-contained fallback if the previous run's executable was not retained.
if not exe.is_file():
    exe = Path(tmp.name) / "sweep"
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
struct Hash{size_t operator()(V const& a)const{U h=1469598103934665603ULL;
 for(int x:a) h=(h^(x+1))*1099511628211ULL;return h;}};
int n,d,t,tick=0;
vector<string> P;
V B,lookup,S,iv,ord,stamp;
unordered_map<U,int> sparse;
vector<V> conjugation,sg;
unordered_map<V,int,Hash> owner;
vector<vector<const V*>> O;
int at(int i,int j){return (unsigned char)P[i][j];}
int get(U k){return lookup.empty()?sparse.at(k):lookup[k];}
int mul(int i,int j){U k=0;for(int z:B) k=k*d+at(i,at(j,z));return get(k);}
U key(string const& a){U k=0;for(int z:B)k=k*d+(unsigned char)a[z];return k;}
void init(){
 cin>>n>>d>>t;assert(n>1&&d<256);
 string e(d,0);for(int j=0;j<d;j++)e[j]=j;
 vector<string> gens(t,e);
 for(auto &g:gens){V seen(d);for(char &c:g){int j;cin>>j;assert(j>=0&&j<d&&!seen[j]++);c=j;}}
 {unordered_map<string,int> I;I[e]=0;P.push_back(e);
 for(int i=0;i<(int)P.size();i++)for(auto &g:gens){string a(d,0);
 for(int j=0;j<d;j++)a[j]=P[i][(unsigned char)g[j]];
 if(I.emplace(a,P.size()).second)P.push_back(a);assert((int)P.size()<=n);}
 assert((int)P.size()==n);for(auto &g:gens)S.push_back(I.at(g));}
 V rem(n);iota(rem.begin(),rem.end(),0);U space=1;
 while(rem.size()>1){V counts(d);for(int i:rem)for(int j=0;j<d;j++)counts[j]+=(at(i,j)==j);
 int z=min_element(counts.begin(),counts.end())-counts.begin();B.push_back(z);
 assert(space<=UINT64_MAX/d);space*=d;
 rem.erase(remove_if(rem.begin(),rem.end(),[&](int i){return at(i,z)!=z;}),rem.end());}
 if(space<=8000000)lookup.assign(space,-1);
 for(int i=0;i<n;i++){U k=key(P[i]);if(lookup.empty())sparse.emplace(k,i);else lookup[k]=i;}
 stamp.resize(n);for(int i=0;i<n;i++){string a=e;for(int j=0;j<d;j++)a[at(i,j)]=j;
 iv.push_back(get(key(a)));assert(mul(i,iv[i])==0);
 int z=i,k=1;while(z){z=mul(z,i);k++;}ord.push_back(k);}
 for(int s:S){V f(n);for(int i=0;i<n;i++)f[i]=mul(mul(s,i),iv[s]);conjugation.push_back(move(f));}
}
void add(V h,V gens){
 sort(h.begin(),h.end());int id=O.size();auto a=owner.emplace(move(h),id);if(!a.second)return;
 O.push_back({&a.first->first});sg.push_back(move(gens));auto &o=O.back();
 for(int i=0;i<(int)o.size();i++)for(auto &f:conjugation){
 V k;k.reserve(o[i]->size());for(int x:*o[i])k.push_back(f[x]);sort(k.begin(),k.end());
 auto b=owner.emplace(move(k),id);if(b.second)o.push_back(&b.first->first);else assert(b.first->second==id);}
}
V extend(V const& h,V ss,int x,int cap){
 ++tick;for(int y:h)stamp[y]=tick;V out=h,reps={0};ss.push_back(x);
 for(int j=0;j<(int)reps.size();j++)for(int s:ss){int z=mul(reps[j],s);if(stamp[z]==tick)continue;
 if(out.size()+h.size()>(size_t)cap)return {};reps.push_back(z);
 for(int a:h){int b=mul(a,z);stamp[b]=tick;out.push_back(b);}}return out;
}
void sweep(){
 init();int f=2*n,deg=1;
 for(;deg<=n;deg++){f/=gcd(f,deg);if(f==1&&n%deg==0)break;}
 V proper;for(int i=1;i<=n/deg;i++)if(n%i==0)proper.push_back(i);
 V whole(n);iota(whole.begin(),whole.end(),0);add({0},{});add(whole,S);
 for(int i=0;i<(int)O.size();i++){if(i==1)continue;
 auto const& h=*O[i][0];V ss=sg[i],inside(n);for(int a:h)inside[a]=1;
 vector<V> maps;
 for(int s:ss){V l(n),r(n);for(int y=0;y<n;y++){l[y]=mul(s,y);r[y]=mul(y,s);}
 maps.push_back(move(l));maps.push_back(move(r));}
 V norm=h,ns=ss,inN=inside;
 for(int y=1;y<n;y++)if(!inN[y]){bool ok=true;for(int s:ss)if(!inside[mul(mul(y,s),iv[y])]){ok=false;break;}
 if(!ok)continue;V m(n);for(int z=0;z<n;z++)m[z]=mul(mul(y,z),iv[y]);maps.push_back(move(m));
 norm=extend(norm,ns,y,n);ns.push_back(y);for(int z:norm)inN[z]=1;}
 assert(norm.size()*O[i].size()==(size_t)n);
 V seen=inside,q;
 for(int x=0;x<n;x++)if(!seen[x]){q.clear();q.push_back(x);seen[x]=1;
 for(int j=0;j<(int)q.size();j++){int y=q[j],z=iv[y];if(!seen[z]){q.push_back(z);seen[z]=1;}
 for(auto &m:maps){z=m[y];if(!seen[z]){q.push_back(z);seen[z]=1;}}}
 int step=lcm((int)h.size(),ord[x]),cap=0;
 for(auto it=proper.rbegin();it!=proper.rend();it++)if(*it%step==0){cap=*it;break;}
 if(cap){V k=extend(h,ss,x,cap);if(!k.empty()){V s=ss;s.push_back(x);add(move(k),move(s));}}}}
 int r=O.size();V sizes(r),diag(r),actual(r),w(r);
 vector<V> M(r,V(r));
 for(int i=0;i<r;i++){sizes[i]=O[i][0]->size();int m=sizes[i]*O[i].size();assert(n%m==0);diag[i]=n/m;}
 for(int i=0;i<r;i++){for(auto h:O[i]){++tick;for(int a:*h)stamp[a]=tick;
 for(int c=0;c<r;c++)if(sizes[i]%sizes[c]==0){bool ok=true;
 for(int s:sg[c])if(stamp[s]!=tick){ok=false;break;}if(ok)M[i][c]+=diag[i];}}
 assert(M[i][i]==diag[i]&&M[i][0]==n/sizes[i]);}
 for(int x=0;x<n;x++){int y=0;V c;do{c.push_back(y);y=mul(y,x);}while(y);
 sort(c.begin(),c.end());actual[owner.at(c)]++;}
 int total=0,ncyc=0;
 for(int c=0;c<r;c++)if(actual[c]){int k=sizes[c],phi=0;
 for(int j=1;j<=k;j++)phi+=gcd(k,j)==1;long long a=1LL*phi*n,b=1LL*k*M[c][c];
 assert(a%b==0&&a/b==actual[c]);w[c]=a/b;total+=w[c];ncyc++;}
 assert(total==n);vector<pair<int,int>> res;
 for(int i=0;i<r;i++){long long burn=0;for(int c=0;c<r;c++)burn+=1LL*M[i][c]*w[c];assert(burn==n);
 if(i==1)continue;bool maximal=true;for(int j=0;j<r;j++)if(j!=1&&j!=i&&M[j][i])maximal=false;
 if(maximal){int D=0;for(int c=0;c<r;c++)if(!M[i][c])D+=w[c];res.emplace_back(D,i);}}
 sort(res.begin(),res.end());cout<<"order="<<n<<" classes="<<r<<" cyclic="<<ncyc<<" unrestricted="<<total<<" maximal_classes="<<res.size()<<"\n";
 for(auto [D,i]:res){int g=gcd(D,n);long long gap=325LL*D-89LL*n;
 cout<<"  H#"<<i<<" index="<<n/sizes[i]<<" D="<<D<<" delta="<<D/g<<"/"<<n/g<<" gap="<<gap;
 if(gap<=0||D==res.front().first){cout<<" missed(class,order,diagonal,weight)=";
 for(int c=0;c<r;c++)if(w[c]&&!M[i][c])cout<<" ("<<c<<","<<sizes[c]<<","<<diag[c]<<","<<w[c]<<")";
 cout<<" Hgens(BFS indices)=";for(int s:sg[i])cout<<s<<",";}cout<<"\n";}
}
int main(){try{sweep();}catch(exception const& e){cerr<<e.what()<<"\n";return 1;}}
'''
    compiler = shutil.which("c++") or shutil.which("g++")
    subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                   input=source, text=True, check=True, timeout=30)

from sympy.combinatorics import Permutation, PermutationGroup

class Field:
    def __init__(self, q):
        p, mod = {
            4: (2, [1,1]), 8: (2, [1,1,0]), 9: (3, [1,0]),
            16: (2, [1,1,0,0]), 25: (5, [2,0]), 27: (3, [1,2,0])
        }.get(q, (q,[0]))
        e = len(mod)
        assert p**e == q
        digits = [[x//p**j % p for j in range(e)] for x in range(q)]
        def pack(a):
            return sum((v%p)*p**j for j,v in enumerate(a[:e]))
        self.q = q
        self.add = [[pack([a+b for a,b in zip(u,v)]) for v in digits] for u in digits]
        self.neg = [row.index(0) for row in self.add]
        def times(u,v):
            h = [0]*(2*e-1)
            for i,a in enumerate(u):
                for j,b in enumerate(v):
                    h[i+j] += a*b
            for i in range(len(h)-1,e-1,-1):
                for j,b in enumerate(mod):
                    h[i-e+j] -= h[i]*b
            return pack(h)
        self.mul = [[times(u,v) for v in digits] for u in digits]
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]
        self.prim = next(a for a in range(1,q)
                         if len({self.power(a,k) for k in range(q-1)}) == q-1)
    def power(self, a, k):
        b = 1
        while k:
            if k&1:
                b = self.mul[b][a]
            a = self.mul[a][a]
            k >>= 1
        return b
    def norm(self,v):
        b = self.inv[next(x for x in v if x)]
        return tuple(self.mul[b][x] for x in v)

def projective(q,n):
    return [(0,)*i+(1,)+tail for i in range(n) for tail in product(range(q),repeat=n-i-1)]

def induced(F, pts, fn):
    ids = {x:i for i,x in enumerate(pts)}
    return [ids[F.norm(fn(x))] for x in pts]

def chosen_transvections(F, pts, directions, inner, coeffs, order):
    candidates = [(v,a) for v in directions for a in coeffs]
    Random(74291).shuffle(candidates)
    gens, P = [], None
    for v,a in candidates:
        def transform(x):
            b = F.mul[a][inner(v,x)]
            return tuple(F.add[z][F.mul[b][w]] for z,w in zip(x,v))
        g = induced(F,pts,transform)
        s = Permutation(g)
        if P is not None and P.contains(s):
            continue
        gens.append(g)
        P = PermutationGroup([Permutation(h) for h in gens])
        k = P.order()
        assert order % k == 0
        if k == order:
            return gens
    raise AssertionError("transvections did not generate the required group")

def unitary(q):
    F = Field(q*q)
    def inner(v,x):
        a = 0
        for b,c in zip(v,x):
            a = F.add[a][F.mul[F.power(b,q)][c]]
        return a
    pts = [v for v in projective(q*q,3) if not inner(v,v)]
    assert len(pts) == q**3+1
    order = q**3*(q**3+1)*(q*q-1)//math.gcd(3,q+1)
    return order, chosen_transvections(F,pts,pts,inner,
           [a for a in range(1,q*q) if F.power(a,q)==F.neg[a]],order)

def symplectic():
    F = Field(3)
    pts = projective(3,4)
    def inner(v,x):
        return (v[0]*x[1]-v[1]*x[0]+v[2]*x[3]-v[3]*x[2])%3
    return 25920, chosen_transvections(F,pts,pts,inner,[1],25920)

def linear3(q):
    F = Field(q)
    pts = projective(q,3)
    fs = [lambda x: (x[2],x[0],x[1])]
    for a in sorted({1,F.prim}):
        fs.append(lambda x,a=a: (F.add[x[0]][F.mul[a][x[1]]],x[1],x[2]))
    return q**3*(q**3-1)*(q*q-1)//math.gcd(3,q-1), [induced(F,pts,f) for f in fs]

def suzuki8():
    F = Field(8)
    A,M = F.add,F.mul
    pts = [(1,x,y,A[A[F.power(x,6)][M[x][y]]][F.power(y,4)])
           for x in range(8) for y in range(8)] + [(0,0,0,1)]
    t = F.prim
    fs = [lambda v:(v[0], A[v[0]][v[1]], A[v[1]][v[2]],
                     A[A[v[0]][v[1]]][A[v[2]][v[3]]]),
          lambda v:(v[0], M[t][v[1]], M[F.power(t,5)][v[2]], M[F.power(t,6)][v[3]]),
          lambda v:v[::-1]]
    return 29120, [induced(F,pts,f) for f in fs]

def linear2(q):
    F = Field(q)
    pts = projective(q,2)
    fs = [lambda x:(F.neg[x[1]],x[0]), lambda x:(F.add[x[0]][x[1]],x[1]),
          lambda x:(F.mul[F.prim][x[0]], F.mul[F.inv[F.prim]][x[1]])]
    return q*(q*q-1)//math.gcd(2,q-1), [induced(F,pts,f) for f in fs]

def cycles(n,*cs):
    g = list(range(n))
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            g[i-1] = j-1
    return g

def mathieu12():
    gs = [cycles(12,tuple(range(1,12))), cycles(12,(3,7,11,8),(4,10,5,6)),
          cycles(12,(1,12),(2,11),(3,6),(4,8),(5,9),(7,10))]
    assert PermutationGroup([Permutation(g) for g in gs]).order()==95040
    return 95040,gs

def limit_memory():
    _,hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = 740*1024**2
    resource.setrlimit(resource.RLIMIT_AS, (min(cap,hard) if hard>=0 else cap, hard))

def run(name, build, seconds):
    if monotonic()-start > 275:
        print(name, "NOT RUN: time budget", flush=True)
        return
    order,gs = build()
    data = f"{order} {len(gs[0])} {len(gs)}\n" + "\n".join(" ".join(map(str,g)) for g in gs)
    t = monotonic()
    try:
        r = subprocess.run([str(exe)], input=data, text=True, capture_output=True,
                           timeout=max(1,min(seconds,279-(t-start))), preexec_fn=limit_memory)
    except subprocess.TimeoutExpired:
        print(name, "INCOMPLETE: timeout", flush=True)
        return
    print(name, f"{monotonic()-t:.2f}s", r.stdout if r.returncode==0
          else f"INCOMPLETE: exit {r.returncode}, {r.stderr[:500]}", flush=True)

for name,build in [("PSU(3,3)",lambda:unitary(3)), ("PSL(3,4)",lambda:linear3(4)),
                   ("Sz(8)",suzuki8), ("PSp(4,3)",symplectic)]:
    run(name,build,23)
for q in (8,16,17,19,23,25,27,29,31):
    run(f"PSL(2,{q})",lambda q=q:linear2(q),8)
run("M12",mathieu12,55)
run("PSU(3,4)",lambda:unitary(4),40)
run("PSU(3,5)",lambda:unitary(5),50)
run("A9",lambda:(181440,[cycles(9,(1,2,3)),cycles(9,tuple(range(1,10)))]),62)
tmp.cleanup()
```
