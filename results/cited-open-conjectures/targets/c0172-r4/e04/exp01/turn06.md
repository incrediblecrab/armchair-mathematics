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
using M=uint32_t; using H=uint64_t; using P=array<int,24>;
int ix(M x){return __builtin_ctz(x);} int sz(M x){return __builtin_popcount(x);}
M b(int i){return M(1)<<i;}
struct G {
    int n=0; array<M,24>a{};
    void edge(int x,int y){a[x]|=b(y);a[y]|=b(x);}
    void cut(int x,int y){a[x]^=b(y);a[y]^=b(x);}
};
G dec(const string&s){
    G g;g.n=s[0]-63;int k=0;
    for(int j=1;j<g.n;j++)for(int i=0;i<j;i++,k++)
        if((s[1+k/6]-63)&(32>>(k%6)))g.edge(i,j);
    return g;
}
string enc(const G&g,const P&q){
    int k=0;string s(1+(g.n*(g.n-1)/2+5)/6,0);
    for(int j=1;j<g.n;j++)for(int i=0;i<j;i++,k++)
        if(g.a[q[i]]&b(q[j]))s[1+k/6]|=32>>(k%6);
    s[0]=g.n;for(char&c:s)c+=63;return s;
}
H mixh(H x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
string canon(const G&g,vector<P>*aut=nullptr){
    H sig[24],tmp[24];
    for(int i=0;i<g.n;i++)sig[i]=mixh(sz(g.a[i])+1);
    for(int k=0;k<2;k++){
        for(int i=0;i<g.n;i++){
            H h=0;for(M t=g.a[i];t;t&=t-1)h+=sig[ix(t)];
            tmp[i]=mixh(3*sig[i]+h);
        }
        copy(tmp,tmp+g.n,sig);
    }
    H mn=*min_element(sig,sig+g.n);pair<H,H>best{UINT64_MAX,UINT64_MAX};
    string ans;P base{};
    for(int x=0;x<g.n;x++)if(sig[x]==mn)for(M m=g.a[x];m;m&=m-1){
        int y=ix(m);if(sig[y]>best.first)continue;
        for(M t=g.a[x]&g.a[y];t;t&=t-1){
            int z=ix(t);pair<H,H>key{sig[y],sig[z]};
            if(key>best)continue;if(key<best){best=key;ans.clear();}
            P q{},first{},second{};q[0]=x;first[x]=y;second[x]=z;
            M seen=b(x);int end=1;
            for(int j=0;j<end;j++){
                int a=q[j],u=first[a],p=ix((g.a[a]&g.a[u])^b(second[a]));
                do{
                    if(!(seen&b(u))){seen|=b(u);q[end++]=u;first[u]=a;second[u]=p;}
                    int v=ix((g.a[a]&g.a[u])^b(p));p=u;u=v;
                }while(u!=first[a]);
            }
            assert(end==g.n);string s=enc(g,q);
            if(ans.empty()||s<ans){ans=s;base=q;if(aut)aut->clear();}
            if(aut&&s==ans){
                P p{};for(int j=0;j<g.n;j++)p[base[j]]=q[j];aut->push_back(p);
            }
        }
    }
    return ans;
}
// Only canonicalize splits along minimum-degree-pair contractible edges.
// Contracting xy creates a nonfacial triangle exactly when the two exclusive
// neighbor sets have a crossing edge (i.e. xy lies on a chordless 4-cycle).
bool preferred(const G&g,int x,int y){
    P deg{};for(int i=0;i<g.n;i++)deg[i]=sz(g.a[i]);
    auto rank=[&](int a,int c){return 32*min(deg[a],deg[c])+max(deg[a],deg[c]);};
    int r=rank(x,y);if(r==132)return true;
    for(int a=0;a<g.n;a++)for(M t=g.a[a]&(b(a)-1);t;t&=t-1){
        int c=ix(t);if(rank(a,c)>=r)continue;
        M A=g.a[a]&~(g.a[c]|b(c)),C=g.a[c]&~(g.a[a]|b(a));
        bool can=true;
        for(M z=A;z;z&=z-1)if(g.a[ix(z)]&C){can=false;break;}
        if(can)return false;
    }
    return true;
}
vector<string> gen(int target){
    G oct;oct.n=6;
    for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(i/2!=j/2)oct.edge(i,j);
    vector<string> v{canon(oct)};
    for(int n=6;n<target;n++){
        unordered_set<string> next;
        for(auto&s:v){
            G g=dec(s);
            for(int x=0;x<n;x++){
                P ring{};int k=0,a=ix(g.a[x]),u=a,p=ix(g.a[x]&g.a[u]);
                do{ring[k++]=u;int z=ix((g.a[x]&g.a[u])^b(p));p=u;u=z;}while(u!=a);
                for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
                    if(!i&&j==k-1)continue;
                    G h=g;h.n++;h.edge(x,n);h.edge(n,ring[i]);h.edge(n,ring[j]);
                    for(int t=i+1;t<j;t++){h.cut(x,ring[t]);h.edge(n,ring[t]);}
                    if(preferred(h,x,n))next.insert(canon(h));
                }
            }
        }
        v.assign(next.begin(),next.end());
        cout<<"ORDER "<<n+1<<" "<<v.size()<<endl;
        if(n==16)assert(v.size()==158428);
    }
    sort(v.begin(),v.end());return v;
}
struct Core{
    G g;int n;M all;P par{},ord{},priority{};array<M,24>E{};array<M,4>cl{};
    vector<M> F,Ds;array<H,24>vh{};
    Core(const G&p,int d){
        g.n=n=p.n-1;all=b(n)-1;
        for(int i=0;i<n;i++)par[i]=i+(i>=d);
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(p.a[par[i]]&b(par[j]))g.edge(i,j);
        M rem=all;
        for(int i=0;i<n;i++){
            assert(sz(g.a[i])>=3);
            for(M m=g.a[i]&(b(i)-1);m;m&=m-1){
                int j=ix(m);
                for(M k=g.a[j]&g.a[i]&(b(j)-1);k;k&=k-1)F.push_back(b(i)|b(j)|(k&-k));
            }
            int v=-1,best=-1;
            for(M t=rem;t;t&=t-1){
                int x=ix(t),z=32*sz(g.a[x]&~rem)+sz(g.a[x]);if(z>best){best=z;v=x;}
            }
            ord[i]=v;rem^=b(v);
        }
        assert(int(F.size())==2*p.n-4-sz(p.a[d])&&F.size()<64);
        for(int j=0;j<int(F.size());j++)for(M t=F[j];t;t&=t-1)vh[ix(t)]|=H(1)<<j;
    }
    int divs(M m)const{return int(bool(m&cl[0]))+bool(m&cl[1])+bool(m&cl[2])+bool(m&cl[3]);}
    M defects()const{
        M D=0;for(int v=0;v<n;v++)if(divs(g.a[v])<3)D|=b(v);return D;
    }
    bool proper(int pos){
        if(pos==n){
            M D=defects();if(!D)return true;
            for(M q:Ds)if((q&D)==q)return false;
            Ds.erase(remove_if(Ds.begin(),Ds.end(),[&](M q){return (q&D)==D;}),Ds.end());
            Ds.push_back(D);return false;
        }
        int v=ord[pos];
        for(M&c:cl)if(!(c&g.a[v])){
            bool fresh=!c;c|=b(v);if(proper(pos+1))return true;c^=b(v);if(fresh)break;
        }
        return false;
    }
    bool solve(M un,M u){
        for(M t=u;t;t&=t-1){
            M N=g.a[ix(t)];int k=sz(N&un);if(k<3&&divs(N)+k<3)return false;
        }
        if(!un)return true;
        int v=-1,best=-1;
        for(M t=un;t;t&=t-1){
            int x=ix(t),ban=divs(E[x]);if(ban==4)return false;
            int k=256*ban+priority[x];if(k>best){best=k;v=x;}
        }
        for(M&c:cl)if(!(c&E[v])){
            bool fresh=!c;c|=b(v);if(solve(un^b(v),u))return true;c^=b(v);if(fresh)break;
        }
        return false;
    }
    bool reduced(M u){
        cl.fill(0);E.fill(0);
        auto clique=[&](M f){for(M t=f;t;t&=t-1)E[ix(t)]|=f^(t&-t);};
        for(M f:F)if(!(u&f))clique(f);
        for(M t=u;t;t&=t-1){M N=g.a[ix(t)];if(sz(N)==3)clique(N);}
        for(int i=0;i<n;i++)priority[i]=4*sz(E[i])+sz(g.a[i]&u);
        return solve(all,u);
    }
    void original(M u)const{
        // Rebuild adjacency including the centers, not just the reduced constraints.
        array<H,64>N{};array<int,64>c{};int nv=n;
        for(int i=0;i<n;i++){N[i]=g.a[i];while(c[i]<4&&!(cl[c[i]]&b(i)))++c[i];assert(c[i]<4);}
        for(M f:F)if(!(f&u)){
            M m=0;N[nv]=f;
            for(M t=f;t;t&=t-1){int v=ix(t);m|=b(c[v]);N[v]|=H(1)<<nv;}
            assert(sz(m)==3);c[nv++]=ix(15^m);
        }
        for(int i=0;i<nv;i++){
            M m=0;for(H t=N[i];t;t&=t-1)m|=b(c[__builtin_ctzll(t)]);
            assert(sz(m)>=min(3,__builtin_popcountll(N[i])));
        }
    }
    M parentmask(M u)const{M w=0;for(M t=u;t;t&=t-1)w|=b(par[ix(t)]);return w;}
};
struct Stats{
    H parents=0,cores=0,skip=0,raw=0,orbits=0,hard=0,hcores=0,wit=0,peak=0;
    int pd=0;string ps;M pu=0;
    void print(int next){
        cout<<"NEXT "<<next<<" TOTALS "<<parents<<" "<<cores<<" "<<skip<<" "<<raw<<" "
            <<orbits<<" "<<hard<<" "<<hcores<<" "<<wit<<endl;
        cout<<"PEAK "<<peak<<" "<<ps<<" "<<pd<<" "<<pu<<endl;
    }
};
struct Item{M u;H hit;};
void test(const string&s,const G&p,int d,const vector<P>&grp,Stats&st){
    Core k(p,d);st.cores++;
    if(k.proper(0)){
        st.skip++;assert(!k.defects());
        for(int i=0;i<k.n;i++)for(M c:k.cl)assert(!(b(i)&c)||!(c&k.g.a[i]));
        return;
    }
    assert(!k.Ds.empty());M forced=0;vector<M> other;
    for(M D:k.Ds){if(sz(D)==1)forced|=D;else other.push_back(D);}
    vector<P> perms;
    for(auto&p:grp)if(p[d]==d){
        P q{};bool id=true;
        for(int i=0;i<k.n;i++){int x=p[k.par[i]];q[i]=x-(x>d);id&=q[i]==i;}
        if(!id)perms.push_back(q);
    }
    static vector<M> seen,unions;
    static M stamp=0;if(seen.size()<=k.all)seen.resize(k.all+1,0);
    ++stamp;assert(stamp);seen[0]=stamp;unions.assign(1,0);
    for(M f:k.F){
        int lim=unions.size();
        for(int j=0;j<lim;j++){
            M w=unions[j]|f;if(seen[w]!=stamp){seen[w]=stamp;unions.push_back(w);}
        }
    }
    vector<Item> left;
    for(M w:unions){
        M u=k.all^w;bool path=false;
        for(M t=u;t;t&=t-1){M N=k.g.a[ix(t)]&u;if(N&(N-1)){path=true;break;}}
        if(!path)continue;st.raw++;
        bool rep=true;
        for(auto&q:perms){
            M im=0;for(M t=u;t;t&=t-1)im|=b(q[ix(t)]);if(im<u){rep=false;break;}
        }
        if(!rep)continue;st.orbits++;
        if(forced&w)continue;
        bool hard=true;for(M D:other)if(!(u&D)){hard=false;break;}
        if(!hard)continue;
        H hit=0;for(M t=u;t;t&=t-1)hit|=k.vh[ix(t)];left.push_back({u,hit});
    }
    if(left.empty())return;st.hard+=left.size();st.hcores++;
    if(left.size()>st.peak){
        st.peak=left.size();st.ps=s;st.pd=d;
        Item a=*min_element(left.begin(),left.end(),[](Item a,Item b){
            return make_pair(__builtin_popcountll(a.hit),a.u)<make_pair(__builtin_popcountll(b.hit),b.u);
        });st.pu=k.parentmask(a.u);
    }
    while(!left.empty()){
        Item a=left.back();
        if(!k.reduced(a.u)){cout<<"CANDIDATE "<<s<<" "<<d<<" "<<k.parentmask(a.u)<<endl;exit(17);}
        k.original(a.u);st.wit++;M D=k.defects();H bad=0;
        for(int i=0;i<int(k.F.size());i++)if(k.divs(k.F[i])<3)bad|=H(1)<<i;
        assert(!(a.u&D)&&!(bad&~a.hit));
        left.erase(remove_if(left.begin(),left.end(),[&](Item h){
            return !(h.u&D)&&!(bad&~h.hit);
        }),left.end());
    }
}
int main(int argc,char**argv){
    using namespace chrono;auto t0=steady_clock::now();
    auto parents=gen(18);int first=stoi(argv[1]);
    H digest=14695981039346656037ULL;
    for(auto&s:parents)for(unsigned char c:s)digest=(digest^c)*1099511628211ULL;
    cout<<"LIST_FNV1A "<<hex<<digest<<dec<<endl;
    Stats st;
    for(int j=first;j<int(parents.size());j++){
        auto&s=parents[j];G g=::dec(s);vector<P>grp;assert(canon(g,&grp)==s&&!grp.empty());st.parents++;
        for(int d=0;d<g.n;d++){
            bool rep=true;for(auto&q:grp)if(q[d]<d){rep=false;break;}
            if(rep)test(s,g,d,grp,st);
        }
        if((j+1-first)%100000==0)st.print(j+1);
        if(duration<double>(steady_clock::now()-t0).count()>263){
            cout<<"TIME_BOUNDARY "<<first<<endl;st.print(j+1);return 0;
        }
    }
    cout<<"COMPLETE_FROM "<<first<<endl;st.print(parents.size());
}
'''
# Disambiguate the graph6 decoder from std::dec.
src=src.replace('<<digest<<dec<<endl','<<digest<<std::dec<<endl')
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"c.cpp").write_text(src)
    subprocess.run(["g++","-O3","-mpopcnt","-std=c++17","c.cpp","-o","run"],cwd=p,check=True)
    t=time.monotonic()
    r=subprocess.run(["./run","0"],cwd=p,text=True,capture_output=True,timeout=279)
    print("Totals: parents deletion_orbits proper_skips raw_U orbit_U "
          "orbit_U_requiring_nonproper cores_requiring_nonproper nonproper_witnesses")
    print(r.stdout,r.stderr,"exit",r.returncode,"seconds",round(time.monotonic()-t,2),flush=True)
    assert r.returncode in (0,17)
```
