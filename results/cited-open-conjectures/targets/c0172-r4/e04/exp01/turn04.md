```python
import subprocess
import tempfile
from pathlib import Path

# Generate and search in one run: the sandbox does not preserve files between turns.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint32_t; using H=uint64_t;
constexpr int K=26;
using P=array<int,K>;
M B(int v){return M(1)<<v;}
int lo(M m){return __builtin_ctz(m);}
int pc(M m){return __builtin_popcount(m);}
struct G{
    int n=0; array<M,K> A{};
    void edge(int a,int b){A[a]|=B(b); A[b]|=B(a);}
    void cut(int a,int b){A[a]^=B(b); A[b]^=B(a);}
};
string enc(const G&g,const P&q){
    int t=0; string s(1+(g.n*(g.n-1)/2+5)/6,0);
    for(int j=1;j<g.n;j++)for(int i=0;i<j;i++,t++)
        if(g.A[q[i]]&B(q[j]))s[1+t/6]|=32>>(t%6);
    s[0]=g.n; for(char&c:s)c+=63; return s;
}
G dec(const string&s){
    G g; g.n=s[0]-63; int t=0;
    for(int j=1;j<g.n;j++)for(int i=0;i<j;i++,t++)
        if((s[1+t/6]-63)&(32>>(t%6)))g.edge(i,j);
    return g;
}
H mixh(H a){
    a^=a>>30; a*=UINT64_C(0xbf58476d1ce4e5b9);
    a^=a>>27; a*=UINT64_C(0x94d049bb133111eb); return a^(a>>31);
}
P rooted(const G&g,int a,int b,int c){
    P q{},first{},second{}; q[0]=a; first[a]=b; second[a]=c;
    int end=1; M known=B(a);
    for(int j=0;j<end;j++){
        int x=q[j],t=first[x],p=lo((g.A[x]&g.A[t])^B(second[x]));
        do{
            if(!(known&B(t))){
                known|=B(t); q[end++]=t; first[t]=x; second[t]=p;
            }
            int z=lo((g.A[x]&g.A[t])^B(p)); p=t; t=z;
        }while(t!=first[x]);
    }
    assert(end==g.n); return q;
}
string canon(const G&g,vector<P>*group=nullptr){
    H sig[K],tmp[K];
    for(int i=0;i<g.n;i++)sig[i]=mixh(pc(g.A[i])+1);
    for(int step=0;step<2;step++){
        for(int i=0;i<g.n;i++){
            H h=0; for(M m=g.A[i];m;m&=m-1)h+=sig[lo(m)];
            tmp[i]=mixh(3*sig[i]+h);
        }
        copy(tmp,tmp+g.n,sig);
    }
    H mina=*min_element(sig,sig+g.n);
    pair<H,H> best{UINT64_MAX,UINT64_MAX}; string ans; P base{};
    for(int a=0;a<g.n;a++)if(sig[a]==mina)
        for(M m=g.A[a];m;m&=m-1){
            int b=lo(m); if(sig[b]>best.first)continue;
            for(M t=g.A[a]&g.A[b];t;t&=t-1){
                int c=lo(t); pair<H,H> key{sig[b],sig[c]};
                if(key>best)continue;
                if(key<best){best=key; ans.clear();}
                P q=rooted(g,a,b,c); string s=enc(g,q);
                if(ans.empty()||s<ans){
                    ans=s; base=q; if(group)group->clear();
                }
                if(group&&s==ans){
                    P p{}; for(int i=0;i<g.n;i++)p[base[i]]=q[i];
                    group->push_back(p);
                }
            }
        }
    return ans;
}
vector<string> generate(int target){
    G oct; oct.n=6;
    for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(i/2!=j/2)oct.edge(i,j);
    vector<string> parents{canon(oct)};
    for(int n=6;n<target;n++){
        unordered_set<string> children;
        for(const auto&s:parents){
            G g=dec(s);
            for(int v=0;v<n;v++){
                int a=lo(g.A[v]), t=a, p=lo(g.A[v]&g.A[a]), k=0;
                P r{};
                do{
                    r[k++]=t; int z=lo((g.A[v]&g.A[t])^B(p)); p=t;t=z;
                }while(t!=a);
                assert(k==pc(g.A[v]));
                for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
                    if(i==0&&j==k-1)continue;
                    G h=g; h.n++; h.edge(v,n); h.edge(n,r[i]); h.edge(n,r[j]);
                    for(int l=i+1;l<j;l++){h.cut(v,r[l]);h.edge(n,r[l]);}
                    children.insert(canon(h));
                }
            }
        }
        parents.assign(children.begin(),children.end());
        sort(parents.begin(),parents.end());
        cout<<"GEN "<<n+1<<" "<<parents.size()<<endl;
    }
    return parents;
}
struct Core{
    G g; int n; M all; P par{},ord{},priority{};
    vector<M> F,Ds; array<M,4> cl{}; array<M,K>E{};
    H nodes=0;
    Core(const G&s,int d){
        g.n=n=s.n-1; all=B(n)-1;
        for(int i=0;i<n;i++)par[i]=i+(i>=d);
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)
            if(s.A[par[i]]&B(par[j]))g.edge(i,j);
        for(int i=0;i<n;i++){
            assert(pc(g.A[i])>=3);
            for(M m=g.A[i]&(B(i)-1);m;m&=m-1){
                int j=lo(m);
                for(M k=g.A[j]&g.A[i]&(B(j)-1);k;k&=k-1)
                    F.push_back(B(i)|B(j)|(k&-k));
            }
        }
        assert(int(F.size())==2*s.n-4-pc(s.A[d]) && F.size()<64);
        M rem=all;
        for(int j=0;j<n;j++){
            int best=-1,v=-1;
            for(M t=rem;t;t&=t-1){
                int x=lo(t),z=32*pc(g.A[x]&~rem)+pc(g.A[x]);
                if(z>best){best=z; v=x;}
            }
            ord[j]=v; rem^=B(v);
        }
    }
    int divs(M m)const{
        return int(bool(cl[0]&m))+bool(cl[1]&m)+bool(cl[2]&m)+bool(cl[3]&m);
    }
    M defects()const{
        M d=0; for(int i=0;i<n;i++)if(divs(g.A[i])<3)d|=B(i);
        return d;
    }
    bool proper(int pos){
        if(pos==n){
            M D=defects(); if(!D)return true;
            for(M b:Ds)if((b&D)==b)return false;
            Ds.erase(remove_if(Ds.begin(),Ds.end(),[&](M b){return (b&D)==D;}),Ds.end());
            Ds.push_back(D); return false;
        }
        int v=ord[pos];
        for(M&c:cl)if(!(c&g.A[v])){
            bool fresh=!c; c|=B(v);
            if(proper(pos+1))return true;
            c^=B(v); if(fresh)break;
        }
        return false;
    }
    bool solve(M un,M u){
        nodes++;
        for(M t=u;t;t&=t-1){
            M N=g.A[lo(t)]; int free=pc(N&un);
            if(free<3&&divs(N)+free<3)return false;
        }
        if(!un)return true;
        int best=-1,v=-1;
        for(M t=un;t;t&=t-1){
            int x=lo(t),ban=divs(E[x]); if(ban==4)return false;
            int k=256*ban+priority[x]; if(k>best){best=k;v=x;}
        }
        for(M&c:cl)if(!(c&E[v])){
            bool fresh=!c; c|=B(v);
            if(solve(un^B(v),u))return true;
            c^=B(v); if(fresh)break;
        }
        return false;
    }
    bool reduced(M u){
        cl.fill(0); E.fill(0); nodes=0;
        auto clique=[&](M f){for(M t=f;t;t&=t-1)E[lo(t)]|=f^(t&-t);};
        for(M f:F)if(!(f&u))clique(f);
        for(M t=u;t;t&=t-1){M N=g.A[lo(t)];if(pc(N)==3)clique(N);}
        for(int i=0;i<n;i++)priority[i]=4*pc(E[i])+pc(g.A[i]&u);
        return solve(all,u);
    }
    void check_original(M u)const{
        vector<vector<int>> N(n); vector<int> col(n);
        for(int i=0;i<n;i++){
            int c=0; while(c<4&&!(cl[c]&B(i)))c++; assert(c<4); col[i]=c;
            for(M t=g.A[i];t;t&=t-1)N[i].push_back(lo(t));
        }
        for(M f:F)if(!(f&u)){
            int v=col.size(),mask=0; N.emplace_back();
            for(M t=f;t;t&=t-1){
                int x=lo(t); mask|=1<<col[x]; N[v].push_back(x); N[x].push_back(v);
            }
            assert(pc(mask)==3); col.push_back(lo(15^mask));
        }
        for(auto&nb:N){
            M mask=0; for(int w:nb)mask|=B(col[w]);
            assert(pc(mask)>=min(3,int(nb.size())));
        }
    }
    M parent_mask(M u)const{
        M m=0; for(M t=u;t;t&=t-1)m|=B(par[lo(t)]); return m;
    }
};
struct Stats{
    H parents=0,cores=0,skip=0,raw=0,orbits=0,need=0,needcores=0,witnesses=0;
    H peak=0,maxnodes=0; string ps,ns; int pd=-1,nd=-1; M nu=0;
    void print(int next){
        cout<<"NEXT "<<next<<" TOTALS "<<parents<<" "<<cores<<" "<<skip<<" "<<raw
            <<" "<<orbits<<" "<<need<<" "<<needcores<<" "<<witnesses<<endl;
        cout<<"PEAK_ORBITS "<<peak<<" "<<ps<<" "<<pd
            <<" MAX_NODES "<<maxnodes<<" "<<ns<<" "<<nd<<" "<<nu<<endl;
    }
};
struct Candidate{M u; H hit;};
bool test(const string&s,const G&g,int d,const vector<P>&grp,Stats&st){
    Core k(g,d); st.cores++;
    if(k.proper(0)){
        st.skip++; assert(k.defects()==0);
        for(int v=0;v<k.n;v++)for(M c:k.cl)assert(!(B(v)&c)||!(k.g.A[v]&c));
        return true;
    }
    assert(!k.Ds.empty());
    vector<P> perms;
    for(const P&p:grp)if(p[d]==d){
        P q{}; bool ident=true;
        for(int i=0;i<k.n;i++){
            int x=p[k.par[i]];q[i]=x-(x>d);ident&=q[i]==i;
        }
        if(!ident)perms.push_back(q);
    }
    static vector<M> seen; static M stamp=0;
    if(seen.size()<=k.all)seen.resize(k.all+1,0);
    ++stamp;assert(stamp);seen[0]=stamp;
    vector<M> unions{0};
    for(M f:k.F){
        int end=unions.size();
        for(int j=0;j<end;j++){
            M w=unions[j]|f;
            if(seen[w]!=stamp){seen[w]=stamp;unions.push_back(w);}
        }
    }
    array<H,K> vh{};
    for(int j=0;j<int(k.F.size());j++)
        for(M t=k.F[j];t;t&=t-1)vh[lo(t)]|=H(1)<<j;
    vector<Candidate> left;
    for(M w:unions){
        M u=k.all^w; bool path=false;
        for(M t=u;t;t&=t-1){
            M z=k.g.A[lo(t)]&u;if(z&(z-1)){path=true;break;}
        }
        if(!path)continue;st.raw++;
        bool rep=true;
        for(const P&p:perms){
            M im=0;for(M t=u;t;t&=t-1)im|=B(p[lo(t)]);
            if(im<u){rep=false;break;}
        }
        if(!rep)continue; st.orbits++;
        bool need=true;
        for(M D:k.Ds)if(!(D&u)){need=false;break;}
        if(!need)continue;
        H hit=0;for(M t=u;t;t&=t-1)hit|=vh[lo(t)];
        left.push_back({u,hit});
    }
    st.need+=left.size();
    if(left.empty())return true;
    st.needcores++;
    if(left.size()>st.peak){st.peak=left.size();st.ps=s;st.pd=d;}
    while(!left.empty()){
        auto [u,hit]=left.back();
        if(!k.reduced(u)){
            cout<<"CANDIDATE "<<s<<" "<<d<<" "<<k.parent_mask(u)<<endl;return false;
        }
        if(k.nodes>st.maxnodes){
            st.maxnodes=k.nodes;st.ns=s;st.nd=d;st.nu=k.parent_mask(u);
        }
        k.check_original(u);st.witnesses++;
        M D=k.defects();H bad=0;
        for(int j=0;j<int(k.F.size());j++)if(k.divs(k.F[j])<3)bad|=H(1)<<j;
        assert(!(u&D)&&!(bad&~hit));
        left.erase(remove_if(left.begin(),left.end(),[&](Candidate a){
            return !(a.u&D)&&!(bad&~a.hit);
        }),left.end());
    }
    return true;
}
int main(int argc,char**argv){
    auto start=chrono::steady_clock::now();
    int n=stoi(argv[1]),from=stoi(argv[2]),to=stoi(argv[3]);
    auto parents=generate(n);to=min(to,int(parents.size()));
    Stats st;
    for(int j=from;j<to;j++){
        const string&s=parents[j]; G g=dec(s);vector<P>grp;
        assert(canon(g,&grp)==s&&!grp.empty());st.parents++;
        for(int d=0;d<n;d++){
            bool first=true;for(auto&p:grp)if(p[d]<d){first=false;break;}
            if(first&&!test(s,g,d,grp,st))return 17;
        }
        if((j+1-from)%4096==0)st.print(j+1);
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>251){
            cout<<"TIME_BOUNDARY"<<endl;st.print(j+1);return 0;
        }
    }
    cout<<"COMPLETE_RANGE "<<from<<" "<<to<<endl;st.print(to);
}
'''
import time
with tempfile.TemporaryDirectory() as tmp:
    p = Path(tmp)
    (p / "a.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", "-mpopcnt", "a.cpp", "-o", "a"],
                   cwd=p, check=True)
    t = time.monotonic()
    run = subprocess.run(["./a", "16", "0", "30926"], cwd=p, capture_output=True,
                         text=True, timeout=278)
    print("Totals fields: parents deletion_orbits proper_skips raw_U orbit_U "
          "orbit_U_requiring_nonproper cores_requiring_nonproper nonproper_witnesses")
    print(run.stdout, run.stderr, "exit", run.returncode,
          "seconds", round(time.monotonic()-t, 2), flush=True)

if run.returncode == 17:
    import itertools as it
    import hashlib
    import networkx as nx
    from pysat.solvers import Glucose3, Minisat22
    _, s, ds, us = next(line for line in run.stdout.splitlines()
                         if line.startswith("CANDIDATE ")).split()
    d, um = int(ds), int(us)
    P = nx.from_graph6_bytes(s.encode())
    assert nx.check_planarity(P)[0] and nx.node_connectivity(P) >= 4
    boundary = nx.cycle_basis(P.subgraph(list(P[d])))
    assert len(boundary) == 1
    H = P.copy()
    H.remove_node(d)
    faces = [f for f in it.combinations(sorted(H), 3)
             if all(H.has_edge(a,b) for a,b in it.combinations(f,2))]
    U = {v for v in H if um & (1 << v)}
    print("outer", boundary[0], "bounded", faces, "untouched", sorted(U), flush=True)
    for i, f in enumerate(faces):
        if U.isdisjoint(f):
            H.add_edges_from((len(P)+i,v) for v in f)
    order = sorted(H)
    def x(v,k): return 1+4*order.index(v)+k
    cnf = []
    for v in order:
        cnf.append([x(v,k) for k in range(4)])
        cnf += [[-x(v,a),-x(v,b)] for a,b in it.combinations(range(4),2)]
        target = min(H.degree(v),3)
        for forbidden in it.combinations(range(4),target-1):
            cnf.append([x(w,k) for w in sorted(H[v])
                        for k in range(4) if k not in forbidden])
    with Glucose3(bootstrap_with=cnf, with_proof=True) as sat:
        assert not sat.solve(), "Original graph is SAT; reject reduced candidate"
        proof = sat.get_proof()
    added = []
    with Minisat22(bootstrap_with=cnf) as check:
        for line in proof:
            if line.startswith("d "):
                continue
            c = list(map(int,line.split()))
            assert c.pop() == 0
            ok, _ = check.propagate(assumptions=[-lit for lit in c])
            assert not ok, ("non-RUP clause", c)
            check.add_clause(c)
            added.append(c)
    assert added and added[-1] == []
    print("Original-constraint RUP verified:", len(order), "vertices,", len(cnf),
          "initial clauses,", len(added), "RUP additions; proof SHA256",
          hashlib.sha256("\n".join(proof).encode()).hexdigest())
else:
    assert run.returncode == 0
```
