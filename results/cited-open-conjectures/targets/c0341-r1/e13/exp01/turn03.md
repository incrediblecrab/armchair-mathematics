```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# Self-contained: no files from a previous sandbox run are needed.
source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using V = vector<int>;
using VV = vector<V>;
using U = uint64_t;
using Chart = pair<V,V>;
int pop(U x) { return __builtin_popcountll(x); }
int first(U x) { assert(x); return __builtin_ctzll(x); }
U bit(int i) { return U(1)<<i; }

struct Map {
    VV f,star;
    V face,nxt,prv,v;
    int D,m,n;
    Map(VV faces): f(move(faces)) {
        D=0; for(auto &a:f) D+=a.size();
        m=D/2; face.resize(D); nxt.resize(D); prv.resize(D); v.assign(D,-1);
        for(int h=0;h<(int)f.size();++h) {
            const V &a=f[h];
            for(int i=0;i<(int)a.size();++i) {
                int d=a[i], t=a[(i+1)%a.size()];
                face[d]=h; nxt[d]=t; prv[t]=d;
            }
        }
        for(int d=0;d<D;++d) if(v[d]<0) {
            int t=d, j=star.size(); V s;
            do { assert(v[t]<0); v[t]=j; s.push_back(t); t=nxt[t^1]; } while(t!=d);
            star.push_back(s);
        }
        n=star.size();
        assert(n-m+(int)f.size()==2);
    }
    string canon(vector<Chart>* charts=nullptr) const {
        array<int,4> bestsig={100,100,100,100};
        vector<pair<int,int>> seeds;
        for(int r:{0,1}) for(int d=0;d<D;++d) {
            array<int,4> sig={(int)f[face[d]].size(),(int)f[face[d^1]].size(),
                              (int)star[v[d^r]].size(),(int)star[v[d^r^1]].size()};
            if(sig<bestsig) { bestsig=sig; seeds.clear(); }
            if(sig==bestsig) seeds.emplace_back(d,r);
        }
        string best;
        for(auto [d,r]:seeds) {
            const V &p=r?prv:nxt;
            int lab[32],order[32],k=0,cursor=0;
            fill(lab,lab+D,-1);
            string key;
            while(true) {
                int start=k;
                while(lab[d]<0) { lab[d]=k; order[k++]=d; d=p[d]; }
                key.push_back(char(k-start));
                while(cursor<k && lab[order[cursor]^1]>=0) ++cursor;
                if(cursor==k) break;
                d=order[cursor]^1;
            }
            assert(k==D); key.push_back(0);
            for(int i=0;i<D;++i) key.push_back(char(lab[order[i]^1]));
            if(best.empty() || key<best) {
                best=key;
                if(charts) charts->clear();
            }
            if(charts && key==best) {
                V vs,es; U seenV=0,seenE=0;
                for(int i=0;i<D;++i) {
                    int u=v[order[i]^r],e=order[i]/2;
                    if(!(seenV&bit(u))) { seenV|=bit(u); vs.push_back(u); }
                    if(!(seenE&bit(e))) { seenE|=bit(e); es.push_back(e); }
                }
                charts->emplace_back(vs,es);
            }
        }
        return best;
    }
};

struct Target {
    int q;
    U full, row[10][35]{};
    int triple[35]{}, state[3][4]{};
    Target(bool cycle) {
        V all;
        for(int x=0;x<128;++x) if(pop(x)==3) all.push_back(x);
        q=cycle?7:35; full=bit(q)-1;
        V cyclic(7);
        for(int i=0;i<7;++i)
            for(int j=0;j<3;++j) cyclic[i]|=1<<((3*i+j)%7);
        for(int i=0;i<q;++i) {
            triple[i]=cycle?cyclic[i]:all[i];
            row[0][i]=bit(i);
            if(cycle) row[1][i]=bit((i+1)%7)|bit((i+6)%7);
            else for(int j=0;j<q;++j) if(!(all[i]&all[j])) row[1][i]|=bit(j);
        }
        for(int L=2;L<=9;++L) for(int i=0;i<q;++i)
            for(U a=row[L-1][i];a;a&=a-1) row[L][i]|=row[1][first(a)];
        int s[3][4]={{0,1,0,1},{0,1,2,1},{0,1,0,6}};
        for(int j=0;j<3;++j) for(int h=0;h<4;++h)
            state[j][h]=cycle?s[j][h]:int(find(all.begin(),all.end(),cyclic[s[j][h]])-all.begin());
    }
};
Target C(true),K(false);

struct Disk {
    int nf,nv;
    VV path;
    int B[4];
    Disk(const Map &H,int root,const V &w):nf(H.f.size()),nv(nf) {
        for(int e=0;e<H.m;++e) {
            V p={H.face[2*e]};
            for(int j=1;j<w[e];++j) p.push_back(nv++);
            p.push_back(H.face[2*e+1]);
            path.push_back(p);
        }
        int k=0;
        for(int d:H.star[root]) {
            int e=d/2,L=w[e];
            for(int j=0;j<L;++j) B[k++]=path[e][(d&1)?L-j:j];
        }
        assert(k==4 && set<int>(B,B+4).size()==4);
        assert(nv==(H.n==5?17:24));
    }
    bool extend(const Target &T,int s) const {
        using Domains=array<U,16>;
        Domains dom{}; fill(dom.begin(),dom.begin()+nf,T.full);
        for(int i=0;i<4;++i) if(B[i]<nf) dom[B[i]]&=bit(T.state[s][i]);
        vector<vector<pair<int,int>>> adj(nf);
        for(auto &p:path) {
            int a=p.front(),b=p.back(),L=p.size()-1;
            if(T.row[L][0]!=T.full) {
                adj[a].emplace_back(b,L); adj[b].emplace_back(a,L);
            }
        }
        Domains sol{};
        auto solve=[&](auto &&self,Domains d,U active)->bool {
            while(active) {
                int a=first(active); active&=active-1;
                if(!d[a]) return false;
                for(auto [b,L]:adj[a]) {
                    U allowed=0;
                    for(U x=d[a];x && (d[b]&~allowed);x&=x-1)
                        allowed|=T.row[L][first(x)];
                    if(d[b]&~allowed) {
                        d[b]&=allowed;
                        if(!d[b]) return false;
                        active|=bit(b);
                    }
                }
            }
            int u=-1;
            for(int i=0;i<nf;++i) if(pop(d[i])>1 && !adj[i].empty()) {
                if(u==-1 || pop(d[i])<pop(d[u]) ||
                   (pop(d[i])==pop(d[u]) && adj[i].size()>adj[u].size())) u=i;
            }
            if(u==-1) { sol=d; return true; }
            for(U x=d[u];x;x&=x-1) {
                d[u]=x&-x;
                if(self(self,d,bit(u))) return true;
            }
            return false;
        };
        if(!solve(solve,dom,bit(nf)-1)) return false;

        // Recover actual triples on every vertex, including all boundary
        // subdivision vertices, and check the paper's definition edge by edge.
        V col(nv,-1);
        for(int i=0;i<nf;++i) col[i]=first(sol[i]);
        for(int i=0;i<4;++i) {
            assert(col[B[i]]<0 || col[B[i]]==T.state[s][i]);
            col[B[i]]=T.state[s][i];
        }
        for(auto &p:path) {
            int L=p.size()-1;
            for(int i=1;i<L;++i) {
                U a=T.row[1][col[p[i-1]]]&T.row[L-i][col[p.back()]];
                if(col[p[i]]<0) col[p[i]]=first(a);
                else assert(a&bit(col[p[i]]));
            }
            for(int i=1;i<=L;++i) {
                int a=T.triple[col[p[i-1]]],b=T.triple[col[p[i]]];
                assert(pop(a)==3 && pop(b)==3 && !(a&b));
            }
        }
        return true;
    }
};

void show(const V &v) {
    cout<<"[";
    for(unsigned i=0;i<v.size();++i) cout<<(i?",":"")<<v[i];
    cout<<"]";
}
struct Stats {
    long long cores=0,marked=0,disks=0,bad=0;
    map<pair<int,int>,long long> masks;
};

void marked(const Map &H,int root,const V &E0,const set<V> &others,Stats &t) {
    ++t.marked;
    int n=H.n,m=H.m;
    V rem(n), w(m,1);
    for(int u=0;u<n;++u) rem[u]=(u==root?4:9)-int(H.star[u].size());
    vector<pair<int,int>> cuts;
    for(int s=1;s<(1<<n);++s) if(!(s&(1<<root)) && pop(s)>1 && pop(s)<n-1) {
        int mask=0,need=pop(s)%2?9:3;
        for(int e=0;e<m;++e)
            if(((s>>H.v[2*e])^(s>>H.v[2*e+1]))&1) mask|=1<<e;
        if(pop(mask)<need) cuts.emplace_back(mask,need);
    }
    V order;
    vector<vector<pair<int,int>>> steps;
    int left=(1<<n)-1;
    while(left) {
        int best=-1,score=1000000;
        vector<pair<int,int>> edges;
        for(int u=0;u<n;++u) if(left&(1<<u)) {
            vector<pair<int,int>> a;
            for(int d:H.star[u]) if(left&(1<<H.v[d^1])) a.emplace_back(d/2,H.v[d^1]);
            int z=a.empty()?0:1;
            for(int j=1;j<(int)a.size();++j) z=z*(rem[u]+j)/j;
            if(z<score) { score=z; best=u; edges=move(a); }
        }
        assert(best>=0);
        order.push_back(best); steps.push_back(edges); left^=1<<best;
    }
    auto visit=[&](auto &&self,int i)->void {
        if(i==n) {
            for(auto [mask,need]:cuts) {
                int sum=0;
                for(int x=mask;x && sum<need;x&=x-1) sum+=w[first(x)];
                if(sum<need) return;
            }
            for(auto &E:others) for(int j=0;j<m;++j) {
                if(w[E[j]]<w[E0[j]]) return;
                if(w[E[j]]>w[E0[j]]) break;
            }
            ++t.disks; Disk G(H,root,w); int cm=0,km=0;
            for(int j=0;j<3;++j) {
                if(G.extend(C,j)) cm|=1<<j, km|=1<<j;
                else if(G.extend(K,j)) km|=1<<j;
            }
            ++t.masks[{cm,km}];
            if(km!=7) {
                ++t.bad;
                if(t.bad<=20) {
                    cout<<"FAILED disk faces=[";
                    for(unsigned j=0;j<H.f.size();++j) { if(j) cout<<","; show(H.f[j]); }
                    cout<<"] root="<<root<<" weights="; show(w);
                    cout<<" boundary="; show(V(G.B,G.B+4)); cout<<" KGmask="<<km<<endl;
                }
            }
            return;
        }
        const auto &a=steps[i];
        auto alloc=[&](auto &&rec,int j,int r)->void {
            if(j==(int)a.size()) { if(!r) self(self,i+1); return; }
            auto [e,v]=a[j];
            int lo=(j+1==(int)a.size())?r:0, hi=min(r,rem[v]);
            for(int x=lo;x<=hi;++x) {
                rem[v]-=x; w[e]=1+x;
                rec(rec,j+1,r-x);
                rem[v]+=x;
            }
        };
        alloc(alloc,0,rem[order[i]]);
    };
    visit(visit,0);
}

void examine(const Map &H,Stats &t) {
    ++t.cores;
    vector<Chart> charts; H.canon(&charts);
    auto &[V0,E0]=charts.front();
    int done=0;
    for(int i=0;i<H.n;++i) {
        int u=V0[i]; if((done&(1<<u)) || H.star[u].size()>4) continue;
        set<V> others;
        for(auto &[vs,es]:charts) {
            done|=1<<vs[i];
            if(vs[i]==u && es!=E0) others.insert(es);
        }
        marked(H,u,E0,others,t);
    }
}

void run(int N) {
    int lim=3*N-6;
    vector<unordered_map<string,Map>> levels(lim+1);
    auto insert=[&](Map H) {
        string key=H.canon();
        levels[H.m].try_emplace(key,move(H));
    };
    for(int n=3;n<=N;++n) {
        V a,b;
        for(int i=0;i<n;++i) { a.push_back(2*i); b.push_back(2*(n-1-i)+1); }
        insert(Map({a,b}));
    }
    Stats t;
    for(int m=3;m<=lim;++m) {
        for(auto &entry:levels[m]) {
            const Map &H=entry.second;
            if(H.n==N) examine(H,t);
            for(int h=0;h<(int)H.f.size();++h) {
                const V &f=H.f[h]; int k=f.size();
                for(int i=0;i<k;++i) for(int j=i+1;j<k;++j) {
                    if(H.star[H.v[f[i]]].size()>=9 || H.star[H.v[f[j]]].size()>=9) continue;
                    for(int L=1;L<=min(1+N-H.n,lim-m);++L) {
                        if(L==1 && (j-i==1 || j-i==k-1)) continue;
                        VV faces=H.f; faces.erase(faces.begin()+h);
                        V a(f.begin()+i,f.begin()+j),b;
                        for(int x=L-1;x>=0;--x) a.push_back(2*(m+x)+1);
                        for(int x=0;x<L;++x) b.push_back(2*(m+x));
                        b.insert(b.end(),f.begin()+j,f.end());
                        b.insert(b.end(),f.begin(),f.begin()+i);
                        faces.push_back(move(a)); faces.push_back(move(b));
                        insert(Map(move(faces)));
                    }
                }
            }
        }
        levels[m].clear();
        if(N==7) cout<<"edges "<<m<<" cumulative cores "<<t.cores<<" disks "<<t.disks<<endl;
    }
    cout<<"INTERIOR "<<N-1<<" cores "<<t.cores<<" marked "<<t.marked
        <<" disks "<<t.disks<<" disks_missing_states "<<t.bad<<endl;
    for(auto &[key,count]:t.masks)
        cout<<"  C7mask "<<key.first<<" KGmask "<<key.second<<" disks "<<count<<endl;
    if(N==5) assert(t.disks==55 && t.bad==0);
}
int main() { run(5); run(7); }
'''
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc is None:
    print("No C++ compiler; need a self-contained Python run.")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = str(Path(td) / "square_disks")
        subprocess.run([cc, "-std=c++17", "-O3", "-x", "c++", "-", "-o", exe],
                       input=source, text=True, check=True)
        subprocess.run([exe], check=True)
```
