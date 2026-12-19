```python
from pathlib import Path
import subprocess, time

work = Path("nt14_split_search")
assert (work/"p16.g6").is_file()
src = r'''
#define main generator_main
#include "gen.cpp"
#undef main
#include <numeric>
#include <limits>
#include <cstdlib>
using P = array<int,CAP>;
P traversal(const Graph &g,int a,int b,int c) {
    P q{}, first{}, second{};
    int end=1; M known=bit(a);
    q[0]=a; first[a]=b; second[a]=c;
    for(int pos=0;pos<end;pos++) {
        int x=q[pos], t=first[x], p=low((g.A[x]&g.A[t])^bit(second[x]));
        do {
            if(!(known&bit(t))) {
                known|=bit(t); q[end++]=t; first[t]=x; second[t]=p;
            }
            int z=low((g.A[x]&g.A[t])^bit(p)); p=t; t=z;
        } while(t!=first[x]);
    }
    assert(end==g.n);
    return q;
}
vector<P> auts(const Graph &g) {
    H sig[CAP],tmp[CAP];
    for(int i=0;i<g.n;i++) sig[i]=mixH(sizeM(g.A[i])+1);
    for(int step=0;step<3;step++) {
        for(int i=0;i<g.n;i++) {
            H a=0;
            for(M m=g.A[i];m;m&=m-1) a+=sig[low(m)];
            tmp[i]=mixH(sig[i]*3+a);
        }
        copy(tmp,tmp+g.n,sig);
    }
    int a=min_element(sig,sig+g.n)-sig, b=low(g.A[a]), c=low(g.A[a]&g.A[b]);
    auto base=traversal(g,a,b,c);
    string ref=write6(g,base.data());
    vector<P> ans;
    for(int x=0;x<g.n;x++) if(sig[x]==sig[a])
        for(M m=g.A[x];m;m&=m-1) {
            int y=low(m); if(sig[y]!=sig[b]) continue;
            for(M t=g.A[x]&g.A[y];t;t&=t-1) {
                int z=low(t); if(sig[z]!=sig[c]) continue;
                auto order=traversal(g,x,y,z);
                if(write6(g,order.data())!=ref) continue;
                P p{};
                for(int i=0;i<g.n;i++) p[base[i]]=order[i];
                ans.push_back(p);
            }
        }
    assert(!ans.empty()); return ans;
}
struct Core {
    Graph g;
    P par{};
    vector<M> F, Ds;
    vector<vector<int>> ns;
    array<M,4> cl{};
    P order{};
    M all;
    int n;
    Core(const Graph &s,int d) {
        g.n=n=s.n-1; all=bit(n)-1;
        for(int i=0;i<n;i++) par[i]=i+(i>=d);
        ns.resize(n);
        for(int i=0;i<n;i++) for(int j=0;j<i;j++)
            if(s.A[par[i]]&bit(par[j])) {
                g.edge(i,j); ns[i].push_back(j); ns[j].push_back(i);
            }
        for(int i=0;i<n;i++) {
            assert(ns[i].size()>=3);
            for(M m=g.A[i]&(bit(i)-1);m;m&=m-1) {
                int j=low(m);
                for(M k=g.A[j]&g.A[i]&(bit(j)-1);k;k&=k-1)
                    F.push_back(bit(i)|bit(j)|(k&-k));
            }
        }
        assert(int(F.size())==2*s.n-4-sizeM(s.A[d]) && F.size()<64);
        M rem=all;
        for(int i=0;i<n;i++) {
            int best=-1,v=-1;
            for(M z=rem;z;z&=z-1) {
                int x=low(z), t=32*sizeM(g.A[x]&~rem)+sizeM(g.A[x]);
                if(t>best) { best=t; v=x; }
            }
            order[i]=v; rem^=bit(v);
        }
    }
    int diversity(M N) const {
        return !!(N&cl[0])+!!(N&cl[1])+!!(N&cl[2])+!!(N&cl[3]);
    }
    M defects() const {
        M D=0;
        for(int i=0;i<n;i++) if(diversity(g.A[i])<3) D|=bit(i);
        return D;
    }
    bool proper(int pos) {
        if(pos==n) {
            M D=defects();
            if(!D) return true;
            for(M b:Ds) if((b&D)==b) return false;
            Ds.erase(remove_if(Ds.begin(),Ds.end(),[&](M b){return (b&D)==D;}),Ds.end());
            Ds.push_back(D);
            return false;
        }
        int v=order[pos];
        for(M &col:cl) if(!(col&g.A[v])) {
            bool fresh=!col;
            col|=bit(v);
            if(proper(pos+1)) return true;
            col^=bit(v);
            if(fresh) break;
        }
        return false;
    }
    array<M,CAP> E{};
    P score{};
    bool search(M un,M u) {
        for(M t=u;t;t&=t-1) {
            M N=g.A[low(t)];
            if(sizeM(N&un)<3 && diversity(N)+sizeM(N&un)<3) return false;
        }
        if(!un) return true;
        int best=-1,v=-1;
        for(M t=un;t;t&=t-1) {
            int x=low(t), excluded=diversity(E[x]);
            if(excluded==4) return false;
            int k=256*excluded+score[x];
            if(k>best) {best=k; v=x;}
        }
        for(M &col:cl) if(!(col&E[v])) {
            bool fresh=!col; col|=bit(v);
            if(search(un^bit(v),u)) return true;
            col^=bit(v);
            if(fresh) break;
        }
        return false;
    }
    bool reduced(M u) {
        cl.fill(0); E.fill(0);
        auto clique=[&](M f) {
            for(M t=f;t;t&=t-1) E[low(t)]|=f^(t&-t);
        };
        for(M f:F) if(!(u&f)) clique(f);
        for(M t=u;t;t&=t-1) {
            M N=g.A[low(t)]; if(sizeM(N)==3) clique(N);
        }
        for(int i=0;i<n;i++) score[i]=4*sizeM(E[i])+sizeM(g.A[i]&u);
        return search(all,u);
    }
    void check_expanded(M u) {
        vector<vector<int>> N=ns; vector<int> colors;
        for(int i=0;i<n;i++) {
            int k=0;
            while(k<4 && !(cl[k]&bit(i))) ++k;
            assert(k<4); colors.push_back(k);
        }
        for(M f:F) if(!(u&f)) {
            int v=colors.size(); N.emplace_back(); int mask=0;
            for(M t=f;t;t&=t-1) {
                int x=low(t); N[v].push_back(x); N[x].push_back(v);
                mask|=1<<colors[x];
            }
            assert(sizeM(mask)==3); colors.push_back(low(15^mask));
        }
        for(const auto &nb:N) {
            int mask=0;
            for(int w:nb) mask|=1<<colors[w];
            assert(sizeM(mask)>=min(3,int(nb.size())));
        }
    }
};
struct Stats {
    H parents=0,cores=0,skip=0,raw=0,orbits=0,hardU=0,nonproperCores=0,witnesses=0;
    H peak=0; string peakGraph; int peakDel=-1;
    void print() {
        cout<<"STATS "<<parents<<" "<<cores<<" "<<skip<<" "<<raw<<" "<<orbits<<" "
            <<hardU<<" "<<nonproperCores<<" "<<witnesses<<endl;
        cout<<"MAX "<<peak<<" "<<peakGraph<<" "<<peakDel<<endl;
    }
};
struct Candidate { M u; H hit; };
void test(const string &s,const Graph &g,int d,const vector<P>&grp,Stats &st) {
    Core k(g,d); st.cores++;
    if(k.proper(0)) {
        st.skip++; assert(k.defects()==0);
        for(int v=0;v<k.n;v++) for(M col:k.cl)
            assert(!(bit(v)&col) || !(k.g.A[v]&col));
        return;
    }
    assert(!k.Ds.empty());
    vector<P> perms;
    for(auto &p:grp) if(p[d]==d) {
        P q{}; bool ident=true;
        for(int i=0;i<k.n;i++) {
            int x=p[k.par[i]]; q[i]=x-(x>d); ident &= q[i]==i;
        }
        if(!ident) perms.push_back(q);
    }
    // Enumerate the distinct unions of bounded triangles: exactly the possible complements of U.
    static vector<uint32_t> seen; static uint32_t stamp=0;
    if(seen.size()<=k.all) seen.resize(k.all+1,0);
    assert(stamp!=UINT32_MAX); ++stamp; seen[0]=stamp;
    vector<M> unions{0};
    for(M f:k.F) {
        int end=unions.size();
        for(int i=0;i<end;i++) {
            M w=unions[i]|f;
            if(seen[w]!=stamp) {seen[w]=stamp; unions.push_back(w);}
        }
    }
    array<H,CAP> vertexHits{};
    for(int j=0;j<int(k.F.size());j++) for(M t=k.F[j];t;t&=t-1)
        vertexHits[low(t)]|=H(1)<<j;
    vector<Candidate> left;
    for(M w:unions) {
        M u=k.all^w;
        bool path=false;
        for(M t=u;t;t&=t-1) {
            M z=k.g.A[low(t)]&u;
            if(z&(z-1)) {path=true;break;}
        }
        if(!path) continue;
        st.raw++;
        bool rep=true;
        for(auto &p:perms) {
            M im=0; for(M t=u;t;t&=t-1) im|=bit(p[low(t)]);
            if(im<u) {rep=false;break;}
        }
        if(!rep) continue;
        st.orbits++;
        bool need=true;
        for(M D:k.Ds) if(!(D&u)) {need=false;break;}
        if(!need) continue;
        H hit=0; for(M t=u;t;t&=t-1) hit|=vertexHits[low(t)];
        left.push_back({u,hit});
    }
    st.hardU+=left.size();
    if(left.empty()) return;
    st.nonproperCores++;
    if(left.size()>st.peak) {st.peak=left.size();st.peakGraph=s;st.peakDel=d;}
    while(!left.empty()) {
        auto [u,hit]=left.back();
        if(!k.reduced(u)) {
            P id{}; iota(id.begin(),id.end(),0);
            cout<<"UNSAT_PARENT "<<s<<" DELETE "<<d<<" U_PARENT";
            for(M t=u;t;t&=t-1) cout<<" "<<k.par[low(t)];
            cout<<endl; exit(17);
        }
        k.check_expanded(u); st.witnesses++;
        M D=k.defects(); H bad=0;
        for(int j=0;j<int(k.F.size());j++) if(k.diversity(k.F[j])<3) bad|=H(1)<<j;
        assert(!(u&D) && !(bad&~hit));
        left.erase(remove_if(left.begin(),left.end(),[&](Candidate a){
            return !(a.u&D) && !(bad&~a.hit);
        }),left.end());
    }
}
int main(int argc,char **argv) {
    int from=stoi(argv[2]), to=stoi(argv[3]);
    ifstream in(argv[1]); assert(in);
    Stats st; string s; int ix=-1;
    while(getline(in,s) && ++ix<to) if(ix>=from) {
        Graph g=read6(s); auto grp=auts(g); st.parents++;
        for(int d=0;d<g.n;d++) {
            bool first=true; for(auto &p:grp) if(p[d]<d) {first=false;break;}
            if(first) test(s,g,d,grp,st);
        }
    }
    st.print(); return 0;
}
'''
(work/"search.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","search.cpp","-o","search"],cwd=work,check=True)
t=time.monotonic()
r=subprocess.run(["./search","p16.g6","0","500"],cwd=work,text=True,capture_output=True,timeout=220)
print(r.stdout,r.stderr,"exit",r.returncode,"seconds",round(time.monotonic()-t,2),flush=True)
```

