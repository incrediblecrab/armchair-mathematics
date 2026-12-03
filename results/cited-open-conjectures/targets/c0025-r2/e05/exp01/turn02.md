```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import product
import shutil
import subprocess
import time

# Build complete tables locally; no external group or subgroup data required.
work = Path(mkdtemp(prefix="marks-sweep-", dir=".")).resolve()
print("Reusable sweep directory:", work.name, flush=True)
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
print("C++ compiler:", compiler, flush=True)
if not compiler:
    raise SystemExit("No compiler; use a Python implementation in the next run.")

src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using V = vector<int>;
using U = uint64_t;
void ck(bool b, const char* m) { if (!b) throw runtime_error(m); }

struct VH {
    size_t operator()(V const& v) const {
        U h=1469598103934665603ULL;
        for(int x:v) h=(h^U(x+1))*1099511628211ULL;
        return h;
    }
};

struct Sweep {
    int n,d;
    vector<string> p;
    V base, direct, gen, inv, ord;
    unordered_map<U,int> hashed;
    vector<V> cg;
    unordered_map<V,int,VH> owner;
    vector<vector<const V*>> orb;
    vector<V> gs;
    V stamp;
    int tick=0;
    int val(const string& a,int j) const {return static_cast<unsigned char>(a[j]);}
    U key(const string& a) const {
        U k=0;
        for(int j:base) k=k*d+val(a,j);
        return k;
    }
    int mul(int a,int b) const {
        U k=0;
        for(int j:base) k=k*d+val(p[a],val(p[b],j));
        return direct.empty()?hashed.at(k):direct[k];
    }
    int rep(int i) const {return orb[i][0]->size();}
    string prod(const string& a,const string& b) const {
        string c(d,0);
        for(int j=0;j<d;j++) c[j]=a[val(b,j)];
        return c;
    }
    void init() {
        int t;
        cin>>n>>d>>t;
        ck(n>1 && d>1 && d<=255 && t>0,"invalid group input");
        string e(d,0);
        for(int j=0;j<d;j++) e[j]=j;
        vector<string> gens(t,e);
        for(auto& g:gens) {
            V used(d);
            for(char& c:g) {
                int j; cin>>j;
                ck(j>=0 && j<d && !used[j]++,"invalid permutation");
                c=j;
            }
        }
        p.reserve(n);
        {
            unordered_map<string,int> idx;
            idx.emplace(e,0); p.push_back(e);
            for(size_t i=0;i<p.size();i++) for(auto& s:gens) {
                string z=prod(p[i],s);
                if(idx.emplace(z,int(p.size())).second) p.push_back(z);
                ck(int(p.size())<=n,"generated group too large");
            }
            ck(int(p.size())==n,"generated group too small");
            for(auto& s:gens) gen.push_back(idx.at(s));
        }
        V stab(n); iota(stab.begin(),stab.end(),0);
        U space=1;
        while(stab.size()>1) {
            V counts(d);
            for(int x:stab) for(int j=0;j<d;j++) counts[j]+=(val(p[x],j)==j);
            int j=min_element(counts.begin(),counts.end())-counts.begin();
            ck(counts[j]<int(stab.size()),"base construction failed");
            base.push_back(j);
            ck(space<=UINT64_MAX/U(d),"base encoding overflow");
            space*=d;
            stab.erase(remove_if(stab.begin(),stab.end(),[&](int x){
                return val(p[x],j)!=j;
            }),stab.end());
        }
        if(space<=8000000) direct.assign(space,-1);
        for(int x=0;x<n;x++) {
            U k=key(p[x]);
            if(direct.empty()) ck(hashed.emplace(k,x).second,"duplicate base image");
            else { ck(direct[k]==-1,"duplicate base image"); direct[k]=x; }
        }
        inv.resize(n); ord.resize(n);
        for(int x=0;x<n;x++) {
            string s=e;
            for(int j=0;j<d;j++) s[val(p[x],j)]=j;
            U k=key(s);
            inv[x]=direct.empty()?hashed.at(k):direct[k];
            ck(mul(x,inv[x])==0,"inverse error");
            int y=x, m=1;
            while(y) {y=mul(y,x); m++;}
            ord[x]=m;
        }
        for(int s:gen) {
            V f(n);
            for(int x=0;x<n;x++) f[x]=mul(mul(s,x),inv[s]);
            cg.push_back(move(f));
        }
        stamp.assign(n,0);
    }
    void reg(V h,const V& generators) {
        sort(h.begin(),h.end());
        int id=orb.size();
        auto a=owner.emplace(move(h),id);
        if(!a.second) return;
        orb.push_back({&a.first->first}); gs.push_back(generators);
        auto& o=orb.back();
        for(size_t i=0;i<o.size();i++) for(auto& f:cg) {
            V k; k.reserve(o[i]->size());
            for(int x:*o[i]) k.push_back(f[x]);
            sort(k.begin(),k.end());
            auto b=owner.emplace(move(k),id);
            if(b.second) o.push_back(&b.first->first);
            else ck(b.first->second==id,"overlapping conjugacy orbits");
        }
    }
    // Enumerate the right cosets of H in <H,x>. An empty return means
    // this subgroup exceeds the proven upper bound on its possible order.
    V extend(const V& h,const V& gens,int x,int cap) {
        int hh=h.size();
        if(cap<hh) return {};
        ++tick;
        for(int a:h) stamp[a]=tick;
        V all=h, reps={0}, ss=gens;
        ss.push_back(x);
        for(size_t j=0;j<reps.size();j++) for(int s:ss) {
            int z=mul(reps[j],s);
            if(stamp[z]==tick) continue;
            if(int(all.size())+hh>cap) return {};
            reps.push_back(z);
            for(int a:h) {
                int b=mul(a,z); stamp[b]=tick; all.push_back(b);
            }
        }
        return all;
    }
    void run() {
        init();
        int remainder=2*n, mindeg=0;
        // A proper coset action of a nonabelian simple group is faithful
        // and even. Its degree divides n and its factorial is divisible by 2n.
        for(int i=1;i<=n;i++) {
            remainder/=gcd(remainder,i);
            if(remainder==1 && n%i==0) {mindeg=i;break;}
        }
        ck(mindeg>=2,"bad index bound");
        V proper;
        for(int i=1;i<=n/mindeg;i++) if(n%i==0) proper.push_back(i);
        V whole(n); iota(whole.begin(),whole.end(),0);
        reg({0},{}); reg(whole,gen);
        for(size_t i=0;i<orb.size();i++) {
            if(i==1) continue;
            const V& h=*orb[i][0];
            V ss=gs[i];
            V in(n);
            for(int a:h) in[a]=1;
            // Partition extension elements under H-left/right translations,
            // N_G(H)-conjugacy, and inversion. Each preserves the class of <H,x>.
            vector<V> maps;
            for(int s:ss) {
                V l(n),r(n);
                for(int y=0;y<n;y++) {l[y]=mul(s,y); r[y]=mul(y,s);}
                maps.push_back(move(l)); maps.push_back(move(r));
            }
            V normal=h, ng=ss, inn=in;
            for(int y=1;y<n;y++) if(!inn[y]) {
                bool yes=true;
                for(int s:ss) if(!in[mul(mul(y,s),inv[y])]) {yes=false;break;}
                if(!yes) continue;
                V f(n);
                for(int z=0;z<n;z++) f[z]=mul(mul(y,z),inv[y]);
                maps.push_back(move(f));
                normal=extend(normal,ng,y,n); ng.push_back(y);
                for(int z:normal) inn[z]=1;
            }
            ck(normal.size()*orb[i].size()==size_t(n),"normalizer mismatch");
            V seen=in, queue;
            for(int x=0;x<n;x++) if(!seen[x]) {
                queue.clear(); queue.push_back(x); seen[x]=1;
                for(size_t j=0;j<queue.size();j++) {
                    int y=queue[j],z=inv[y];
                    if(!seen[z]) {seen[z]=1;queue.push_back(z);}
                    for(auto& f:maps) {
                        z=f[y]; if(!seen[z]) {seen[z]=1;queue.push_back(z);}
                    }
                }
                int step=lcm(int(h.size()),ord[x]),cap=0;
                for(auto it=proper.rbegin();it!=proper.rend();it++)
                    if(*it%step==0) {cap=*it; break;}
                if(!cap) continue;
                V k=extend(h,ss,x,cap);
                if(!k.empty()) {V s=ss; s.push_back(x); reg(move(k),s);}
            }
        }
        int r=orb.size();
        V diag(r),actual(r);
        vector<V> M(r,V(r));
        for(int i=0;i<r;i++) {
            int factor=rep(i)*int(orb[i].size());
            ck(n%factor==0,"diagonal not integral");
            diag[i]=n/factor;
            for(auto hp:orb[i]) {
                ++tick;
                for(int a:*hp) stamp[a]=tick;
                for(int k=0;k<r;k++) {
                    if(rep(i)%rep(k)) continue;
                    bool contained=true;
                    for(int s:gs[k]) if(stamp[s]!=tick) {contained=false;break;}
                    if(contained) M[i][k]+=diag[i];
                }
            }
            ck(M[i][i]==diag[i] && M[i][0]==n/rep(i),"bad row");
        }
        for(int x=0;x<n;x++) {
            V c; int y=0;
            do {c.push_back(y);y=mul(y,x);} while(y);
            sort(c.begin(),c.end());
            actual[owner.at(c)]++;
        }
        V w(r);
        int total=0,cc=0;
        for(int c=0;c<r;c++) if(actual[c]) {
            int m=rep(c),phi=0;
            for(int k=1;k<=m;k++) phi+=gcd(k,m)==1;
            long long a=1LL*phi*n,b=1LL*m*M[c][c];
            ck(a%b==0 && a/b==actual[c],"cyclic generator checksum");
            w[c]=a/b; total+=w[c]; cc++;
        }
        ck(total==n,"unrestricted mass mismatch");
        vector<pair<int,int>> results;
        V maxima;
        for(int i=0;i<r;i++) {
            long long burn=0;
            for(int c=0;c<r;c++) burn+=1LL*w[c]*M[i][c];
            ck(burn==n,"Burnside checksum");
            if(i==1) continue;
            bool maximal=true;
            for(int j=0;j<r;j++) if(j!=1 && j!=i && M[j][i]) maximal=false;
            if(maximal) {
                int D=0;
                for(int c=0;c<r;c++) if(!M[i][c]) D+=w[c];
                results.emplace_back(D,i); maxima.push_back(i);
            }
        }
        sort(results.begin(),results.end());
        cout<<"order="<<n<<" classes="<<r<<" cyclic="<<cc<<" unrestricted="<<total
            <<" maximal_classes="<<maxima.size()<<"\n";
        for(auto [D,i]:results) {
            int g=gcd(D,n); long long gap=325LL*D-89LL*n;
            cout<<"  H#"<<i<<" index="<<n/rep(i)<<" D="<<D<<" delta="<<D/g<<"/"<<n/g
                <<" gap="<<gap;
            if(D==results.front().first || gap<=0) {
                cout<<" missed(class,order,diagonal,weight)=";
                for(int c=0;c<r;c++) if(w[c] && !M[i][c])
                    cout<<" ("<<c<<","<<rep(c)<<","<<diag[c]<<","<<w[c]<<")";
                cout<<" Hgens(BFS indices)=";
                for(int s:gs[i]) cout<<s<<",";
            }
            cout<<"\n";
        }
    }
};
int main(){
    try { Sweep s; s.run(); }
    catch(const exception& e){cerr<<"ERROR: "<<e.what()<<"\n";return 1;}
}
'''
(work/"sweep.cc").write_text(src)
exe = work/"sweep"
subprocess.run([compiler, "-O3", "-std=c++17", str(work/"sweep.cc"), "-o", str(exe)], check=True)

def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1] = j-1
    return p

def sl3(q):
    def norm(v):
        a = next(x for x in v if x)
        return tuple(x*pow(a,-1,q)%q for x in v)
    pts = sorted({norm(v) for v in product(range(q),repeat=3) if any(v)})
    return [[pts.index(norm(f(x,y,z))) for x,y,z in pts] for f in
            (lambda x,y,z: ((x+y)%q,y,z), lambda x,y,z: (z,x,y))]

def run(name, order, gs, limit):
    data = f"{order} {len(gs[0])} {len(gs)}\n" + "\n".join(" ".join(map(str,g)) for g in gs)
    start = time.monotonic()
    try:
        r = subprocess.run([str(exe)], input=data, text=True, capture_output=True, timeout=limit)
        print(name, f"({time.monotonic()-start:.2f}s)", r.stdout, r.stderr, flush=True)
    except subprocess.TimeoutExpired:
        print(name, "NOT COMPLETED before time limit", flush=True)

run("M11", 7920, [cyc(11,tuple(range(1,12))),cyc(11,(3,7,11,8),(4,10,5,6))], 65)
run("PSL(3,3)", 5616, sl3(3), 45)
run("A7", 2520, [cyc(7,(1,2,3)),cyc(7,tuple(range(1,8)))], 30)
run("A8", 20160, [cyc(8,(1,2,3)),cyc(8,tuple(range(2,9)))], 125)
```
