```python
import subprocess, tempfile, time
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint32_t; using H=uint64_t;
constexpr int K=26;
using P=array<int,K>;
M bit(int i){return M(1)<<i;}
int ix(M x){return __builtin_ctz(x);}
int sz(M x){return __builtin_popcount(x);}
struct G{
    int n=0; array<M,K> a{};
    void edge(int x,int y){a[x]|=bit(y); a[y]|=bit(x);}
    void cut(int x,int y){a[x]^=bit(y); a[y]^=bit(x);}
};
string enc(const G&g,const P&q){
    int i=0; string s(1+(g.n*(g.n-1)/2+5)/6,0);
    for(int y=1;y<g.n;y++)for(int x=0;x<y;x++,i++)
        if(g.a[q[x]]&bit(q[y]))s[1+i/6]|=32>>(i%6);
    s[0]=g.n; for(char&c:s)c+=63; return s;
}
G dec(const string&s){
    G g;g.n=s[0]-63;int i=0;
    for(int y=1;y<g.n;y++)for(int x=0;x<y;x++,i++)
        if((s[1+i/6]-63)&(32>>(i%6)))g.edge(x,y);
    return g;
}
H mixh(H a){
    a^=a>>30;a*=UINT64_C(0xbf58476d1ce4e5b9);
    a^=a>>27;a*=UINT64_C(0x94d049bb133111eb);return a^(a>>31);
}
P root(const G&g,int a,int b,int c){
    P q{},first{},second{};q[0]=a;first[a]=b;second[a]=c;M known=bit(a);
    int end=1;
    for(int i=0;i<end;i++){
        int x=q[i],y=first[x],p=ix((g.a[x]&g.a[y])^bit(second[x]));
        do{
            if(!(known&bit(y))){known|=bit(y);q[end++]=y;first[y]=x;second[y]=p;}
            int z=ix((g.a[x]&g.a[y])^bit(p));p=y;y=z;
        }while(y!=first[x]);
    }
    assert(end==g.n);return q;
}
string canon(const G&g,vector<P>*aut=nullptr){
    H sig[K],tmp[K];
    for(int i=0;i<g.n;i++)sig[i]=mixh(sz(g.a[i])+1);
    for(int k=0;k<2;k++){
        for(int i=0;i<g.n;i++){
            H h=0;for(M t=g.a[i];t;t&=t-1)h+=sig[ix(t)];
            tmp[i]=mixh(3*sig[i]+h);
        }
        copy(tmp,tmp+g.n,sig);
    }
    H mina=*min_element(sig,sig+g.n);pair<H,H> best{UINT64_MAX,UINT64_MAX};
    string ans;P base{};
    for(int a=0;a<g.n;a++)if(sig[a]==mina)for(M m=g.a[a];m;m&=m-1){
        int b=ix(m);if(sig[b]>best.first)continue;
        for(M t=g.a[a]&g.a[b];t;t&=t-1){
            int c=ix(t);pair<H,H> key{sig[b],sig[c]};
            if(key>best)continue;
            if(key<best){best=key;ans.clear();}
            P q=root(g,a,b,c);string s=enc(g,q);
            if(ans.empty()||s<ans){ans=s;base=q;if(aut)aut->clear();}
            if(aut&&s==ans){
                P p{};for(int j=0;j<g.n;j++)p[base[j]]=q[j];aut->push_back(p);
            }
        }
    }
    return ans;
}
vector<string> gen(int target){
    G o;o.n=6;for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(i/2!=j/2)o.edge(i,j);
    vector<string> v{canon(o)};
    for(int n=6;n<target;n++){
        unordered_set<string> next;
        for(const string&s:v){
            G g=dec(s);
            for(int x=0;x<n;x++){
                P r{};int k=0,a=ix(g.a[x]),y=a,p=ix(g.a[x]&g.a[a]);
                do{r[k++]=y;int z=ix((g.a[x]&g.a[y])^bit(p));p=y;y=z;}while(y!=a);
                assert(k==sz(g.a[x]));
                for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
                    if(!i&&j==k-1)continue;
                    G h=g;h.n++;h.edge(x,n);h.edge(n,r[i]);h.edge(n,r[j]);
                    for(int t=i+1;t<j;t++){h.cut(x,r[t]);h.edge(n,r[t]);}
                    next.insert(canon(h));
                }
            }
        }
        v.assign(next.begin(),next.end());
        cout<<"ORDER "<<n+1<<" "<<v.size()<<endl;
    }
    sort(v.begin(),v.end());return v;
}
struct Core{
    G g;int n;M all;P par{},ord{},priority{};array<M,K>E{};
    array<M,4> cl{};vector<M> F,Ds;array<H,K> vh{};
    Core(const G&p,int d){
        g.n=n=p.n-1;all=bit(n)-1;
        for(int i=0;i<n;i++)par[i]=i+(i>=d);
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(p.a[par[i]]&bit(par[j]))g.edge(i,j);
        M rem=all;
        for(int i=0;i<n;i++){
            assert(sz(g.a[i])>=3);
            for(M m=g.a[i]&(bit(i)-1);m;m&=m-1){
                int j=ix(m);
                for(M k=g.a[i]&g.a[j]&(bit(j)-1);k;k&=k-1)
                    F.push_back(bit(i)|bit(j)|(k&-k));
            }
            int best=-1,v=-1;
            for(M t=rem;t;t&=t-1){
                int x=ix(t),z=32*sz(g.a[x]&~rem)+sz(g.a[x]);
                if(z>best){best=z;v=x;}
            }
            ord[i]=v;rem^=bit(v);
        }
        assert(int(F.size())==2*p.n-4-sz(p.a[d])&&F.size()<64);
        for(int j=0;j<int(F.size());j++)for(M t=F[j];t;t&=t-1)vh[ix(t)]|=H(1)<<j;
    }
    int divs(M m)const{
        return int(bool(cl[0]&m))+bool(cl[1]&m)+bool(cl[2]&m)+bool(cl[3]&m);
    }
    M defects()const{
        M d=0;for(int i=0;i<n;i++)if(divs(g.a[i])<3)d|=bit(i);
        return d;
    }
    bool proper(int pos){
        if(pos==n){
            M D=defects();if(!D)return true;
            for(M b:Ds)if((b&D)==b)return false;
            Ds.erase(remove_if(Ds.begin(),Ds.end(),[&](M b){return (b&D)==D;}),Ds.end());
            Ds.push_back(D);return false;
        }
        int v=ord[pos];
        for(M&c:cl)if(!(c&g.a[v])){
            bool fresh=!c;c|=bit(v);if(proper(pos+1))return true;
            c^=bit(v);if(fresh)break;
        }
        return false;
    }
    bool solve(M un,M u){
        for(M t=u;t;t&=t-1){
            M N=g.a[ix(t)];int k=sz(N&un);
            if(k<3&&divs(N)+k<3)return false;
        }
        if(!un)return true;
        int best=-1,v=-1;
        for(M t=un;t;t&=t-1){
            int x=ix(t),ban=divs(E[x]);if(ban==4)return false;
            int k=256*ban+priority[x];if(k>best){best=k;v=x;}
        }
        for(M&c:cl)if(!(c&E[v])){
            bool fresh=!c;c|=bit(v);if(solve(un^bit(v),u))return true;
            c^=bit(v);if(fresh)break;
        }
        return false;
    }
    bool reduced(M u){
        cl.fill(0);E.fill(0);
        auto clique=[&](M m){for(M t=m;t;t&=t-1)E[ix(t)]|=m^(t&-t);};
        for(M f:F)if(!(u&f))clique(f);
        for(M t=u;t;t&=t-1){M N=g.a[ix(t)];if(sz(N)==3)clique(N);}
        for(int i=0;i<n;i++)priority[i]=4*sz(E[i])+sz(g.a[i]&u);
        return solve(all,u);
    }
    void original(M u){
        vector<vector<int>> N(n);vector<int>C(n);
        for(int i=0;i<n;i++){
            int c=0;while(c<4&&!(cl[c]&bit(i)))c++;assert(c<4);C[i]=c;
            for(M t=g.a[i];t;t&=t-1)N[i].push_back(ix(t));
        }
        for(M f:F)if(!(u&f)){
            int v=C.size();M colors=0;N.emplace_back();
            for(M t=f;t;t&=t-1){
                int x=ix(t);colors|=bit(C[x]);N[v].push_back(x);N[x].push_back(v);
            }
            assert(sz(colors)==3);C.push_back(ix(15^colors));
        }
        for(auto&nb:N){
            M colors=0;for(int w:nb)colors|=bit(C[w]);assert(sz(colors)>=min(3,int(nb.size())));
        }
    }
};
struct Stats{
    H parents=0,cores=0,skip=0,raw=0,orbits=0,hard=0,hardcores=0,witnesses=0;
    H peak=0;string hardest;int del=-1;M example=0;
    void print(int next){
        cout<<"NEXT "<<next<<" TOTALS "<<parents<<" "<<cores<<" "<<skip<<" "<<raw<<" "
            <<orbits<<" "<<hard<<" "<<hardcores<<" "<<witnesses<<endl;
        cout<<"PEAK_HARD_ORBITS "<<peak<<" "<<hardest<<" DELETE "<<del<<" EXAMPLE_PARENT_MASK "<<example<<endl;
    }
};
struct Item{M u;H hit;};
void test(const string&s,const G&p,int d,const vector<P>&grp,Stats&st){
    Core k(p,d);st.cores++;
    if(k.proper(0)){
        st.skip++;assert(k.defects()==0);
        for(int v=0;v<k.n;v++)for(M c:k.cl)assert(!(bit(v)&c)||!(c&k.g.a[v]));
        return;
    }
    assert(!k.Ds.empty());
    vector<P> perms;
    for(const P&p:grp)if(p[d]==d){
        P q{};bool id=true;
        for(int i=0;i<k.n;i++){int j=p[k.par[i]];q[i]=j-(j>d);id&=q[i]==i;}
        if(!id)perms.push_back(q);
    }
    static vector<M> seen;static M stamp=0;
    if(seen.size()<=k.all)seen.resize(k.all+1,0);
    assert(++stamp);seen[0]=stamp;vector<M> unions{0};
    for(M f:k.F){
        int lim=unions.size();
        for(int j=0;j<lim;j++){
            M w=unions[j]|f;
            if(seen[w]!=stamp){seen[w]=stamp;unions.push_back(w);}
        }
    }
    vector<Item> left;
    for(M w:unions){
        M u=k.all^w;bool path=false;
        for(M t=u;t;t&=t-1){M z=k.g.a[ix(t)]&u;if(z&(z-1)){path=true;break;}}
        if(!path)continue;st.raw++;
        bool rep=true;
        for(auto&q:perms){
            M im=0;for(M t=u;t;t&=t-1)im|=bit(q[ix(t)]);
            if(im<u){rep=false;break;}
        }
        if(!rep)continue;st.orbits++;
        bool hard=true;
        for(M b:k.Ds)if(!(b&u)){hard=false;break;}
        if(!hard)continue;
        H hit=0;for(M t=u;t;t&=t-1)hit|=k.vh[ix(t)];
        left.push_back({u,hit});
    }
    if(left.empty())return;
    st.hard+=left.size();st.hardcores++;
    auto parentmask=[&](M u){M a=0;for(M t=u;t;t&=t-1)a|=bit(k.par[ix(t)]);return a;};
    if(left.size()>st.peak){
        st.peak=left.size();st.hardest=s;st.del=d;
        // Prefer a small hard U with many marked faces for an independent count.
        auto best=min_element(left.begin(),left.end(),[](Item a,Item b){
            return make_pair(__builtin_popcountll(a.hit),a.u)<make_pair(__builtin_popcountll(b.hit),b.u);
        });
        st.example=parentmask(best->u);
    }
    while(!left.empty()){
        Item a=left.back();
        if(!k.reduced(a.u)){
            cout<<"CANDIDATE "<<s<<" "<<d<<" "<<parentmask(a.u)<<endl;exit(17);
        }
        k.original(a.u);st.witnesses++;
        M D=k.defects();H bad=0;
        for(int j=0;j<int(k.F.size());j++)if(k.divs(k.F[j])<3)bad|=H(1)<<j;
        assert(!(a.u&D)&&!(bad&~a.hit));
        left.erase(remove_if(left.begin(),left.end(),[&](Item b){
            return !(b.u&D)&&!(bad&~b.hit);
        }),left.end());
    }
}
int main(){
    using namespace chrono;auto t0=steady_clock::now();
    auto parents=gen(17);Stats st;
    for(int j=0;j<int(parents.size());j++){
        const string&s=parents[j];G g=dec(s);vector<P>grp;
        assert(canon(g,&grp)==s&&!grp.empty());st.parents++;
        for(int d=0;d<g.n;d++){
            bool rep=true;for(const P&q:grp)if(q[d]<d){rep=false;break;}
            if(rep)test(s,g,d,grp,st);
        }
        if((j+1)%32768==0)st.print(j+1);
        if(duration<double>(steady_clock::now()-t0).count()>263){
            cout<<"TIME_BOUNDARY"<<endl;st.print(j+1);return 0;
        }
    }
    cout<<"COMPLETE"<<endl;st.print(parents.size());
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    (path/"run.cpp").write_text(src)
    subprocess.run(["g++","-O3","-mpopcnt","-std=c++17","run.cpp","-o","run"],
                   cwd=path,check=True)
    t=time.monotonic()
    r=subprocess.run(["./run"],cwd=path,text=True,capture_output=True,timeout=283)
    print("Totals: parents deletion_orbits proper_skips raw_U orbit_U "
          "orbit_U_requiring_nonproper cores_requiring_nonproper nonproper_witnesses")
    print(r.stdout,r.stderr,"exit",r.returncode,"seconds",round(time.monotonic()-t,2),flush=True)
    assert r.returncode in (0,17)
```
