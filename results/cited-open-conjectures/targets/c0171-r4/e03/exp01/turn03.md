```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess

with TemporaryDirectory(prefix="randic4-") as tmp:
    wd = Path(tmp)
    trees = []
    def key(a, D):
        def root(i, p):
            return tuple(sorted(root(j, i) for j in a[i] if j != p))
        x = D//2
        return (root(x, -1) if D%2 == 0 else
                tuple(sorted((root(x, x+1), root(x+1, x)))))
    def reduced(a):
        for u, ns in enumerate(a):
            if len(ns) == 2:
                continue
            for v in ns:
                p, l = u, 1
                while len(a[v]) == 2:
                    p, v = v, next(w for w in a[v] if w != p)
                    l += 1
                if l > 3:
                    return False
        return True
    for D in range(1, 16):
        path = tuple(tuple(w for w in (i-1, i+1) if 0 <= w <= D) for i in range(D+1))
        layer = [(path, tuple(range(D+1)), tuple(range(D,-1,-1)))]
        for extra in range(5):
            n = D+1+extra
            b = n-2*((D+1)//2)
            if b > 4:
                break
            nxt = {}
            for a, da, db in layer:
                if reduced(a):
                    trees.append([n]+[z for i,ns in enumerate(a) for j in ns if i<j for z in (i,j)])
                if b < 4:
                    for v in range(n):
                        if max(da[v],db[v]) < D:
                            h = list(a)
                            h[v] += (n,)
                            h = tuple(h+[(v,)])
                            nxt.setdefault(key(h,D),(h,da+(da[v]+1,),db+(db[v]+1,)))
            layer = nxt.values()
    assert len(trees) == 374
    code = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
U bit(int i){return U(1)<<i;}
int pc(U s){return __builtin_popcountll(s);}
int pop(U &s){int i=__builtin_ctzll(s);s&=s-1;return i;}
U mix(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct G{
    int n=0;U a[64]{};
    U all()const{return n==64?~U(0):bit(n)-1;}
    void edge(int u,int v){a[u]|=bit(v);a[v]|=bit(u);}
    void del(int u,int v){a[u]^=bit(v);a[v]^=bit(u);}
    int nv(){if(n==64)throw runtime_error("order limit");return n++;}
    U hood(U s)const{U t=0;while(s)t|=a[pop(s)];return t;}
    int radius()const{
        int r=n;
        for(int i=0;i<n;i++){U f=bit(i),s=f;int j=0;
            while(s!=all()&&j<r){f=hood(f)&~s;if(!f)throw runtime_error("disconnected");s|=f;++j;}
            r=min(r,j);
        }return r;
    }
};
void show(const G &g){cout<<" adjacency";for(int i=0;i<g.n;i++){cout<<" "<<i<<":";for(U s=g.a[i];s;)cout<<pop(s)<<",";}cout<<endl;}
struct C{int u,w,v,l;U inner;};
vector<C> chains(const G &g){
    U used[64]{};vector<C> c;
    for(int u=0;u<g.n;u++)if(pc(g.a[u])!=2)for(U s=g.a[u];s;){
        int w=pop(s);if(used[u]&bit(w))continue;int p=u,v=w,l=1;U inner=0;
        while(pc(g.a[v])==2){inner|=bit(v);int z=__builtin_ctzll(g.a[v]&~bit(p));p=v;v=z;l++;}
        used[u]|=bit(w);used[v]|=bit(p);c.push_back({u,w,v,l,inner});
    }return c;
}
bool reduced(const G &g){
    U two=0;for(int i=0;i<g.n;i++)if(pc(g.a[i])==2)two|=bit(i);
    if(two==g.all())return false;
    for(U it=g.all()^two;it;){int u=pop(it);for(U s=g.a[u]&two;s;){
        int v=pop(s),p=u,l=1;
        while(two&bit(v)){if(l==4)return false;int z=__builtin_ctzll(g.a[v]&~bit(p));p=v;v=z;l++;}
        if(l==4&&v!=u)return false;
    }}return true;
}
U expand(G &g,C c,int extra){
    int p=c.u;U a=c.inner;g.del(p,c.w);
    while(extra--){int z=g.nv();g.edge(p,z);p=z;a|=bit(z);}
    g.edge(p,c.w);return a;
}
struct Dist{
    U far[64][34];unsigned char d[64][64],ord[64];int t;
    bool init(const G &g){
        t=max(1,(g.n-3)/2);int start=0;
        for(int i=1;i<g.n;i++)if(pc(g.a[i])>pc(g.a[start]))start=i;
        for(int k=0;k<g.n;k++){
            int i=k==0?start:k==start?0:k;ord[k]=i;
            U fr=bit(i),seen=0;memset(d[i],t,g.n);
            for(int j=0;j<t;j++){
                far[i][j]=g.all()^seen;
                if(!fr)return false;
                for(U s=fr;s;)d[i][pop(s)]=j;
                seen|=fr;if(j+1<t)fr=g.hood(fr)&~seen;
            }
            if(!(far[i][t]=g.all()^seen))return false;
        }
        sort(ord,ord+g.n,[&](int i,int j){return pc(far[i][t])<pc(far[j][t]);});return true;
    }
    bool chord(int n,int u,int v)const{
        for(int k=0;k<n;k++){int i=ord[k];
            if(!(far[i][t]&far[v][max(0,t-1-d[i][u])]&far[u][max(0,t-1-d[i][v])]))return false;
        }return true;
    }
};
bool match(const G &g,const U *a,U rem,const U *cand){
    if(!rem)return true;int x=-1,best=65;
    for(U s=rem;s;){int i=pop(s),p=pc(cand[i]);if(p<best){best=p;x=i;if(p<=1)break;}}
    if(!best)return false;rem^=bit(x);
    for(U s=cand[x];s;){
        int w=pop(s);U next[64];bool ok=true;
        for(U z=rem;z;){int y=pop(z);U v=cand[y]&~bit(w)&((g.a[x]&bit(y))?a[w]:~a[w]);
            if(!v){ok=false;break;}next[y]=v;
        }if(ok&&match(g,a,rem,next))return true;
    }return false;
}
using DB=unordered_multimap<U,vector<U>>;
bool put(DB &db,const G &g){
    U h[64],v[64];
    for(int i=0;i<g.n;i++)h[i]=mix(pc(g.a[i])+17);
    for(int round=0;round<3;round++){
        for(int i=0;i<g.n;i++){U x=0;for(U s=g.a[i];s;)x+=h[pop(s)];v[i]=mix(h[i]+0x9e3779b97f4a7c15ULL*x);}
        memcpy(h,v,sizeof(U)*g.n);
    }
    U key=mix(g.n);for(int i=0;i<g.n;i++)key+=h[i];auto rr=db.equal_range(key);
    for(auto it=rr.first;it!=rr.second;++it){
        auto &q=it->second;if(q.size()!=2u*g.n)continue;U cand[64];bool ok=true;
        for(int i=0;i<g.n;i++){U s=0;for(int j=0;j<g.n;j++)if(h[i]==q[g.n+j])s|=bit(j);if(!s){ok=false;break;}cand[i]=s;}
        if(ok&&match(g,q.data(),g.all(),cand))return false;
    }
    vector<U> q;q.reserve(2*g.n);q.insert(q.end(),g.a,g.a+g.n);q.insert(q.end(),h,h+g.n);db.emplace(key,move(q));return true;
}
int score(int p,int q){return 8*min(p,q)+max(p,q);}
int stableScore(const G &g){
    // A nonbridge between branch vertices survives every permitted chain expansion.
    int best=0;
    for(int u=0;u<g.n;u++)if(pc(g.a[u])>=3)
        for(U s=g.a[u]&~(bit(u)-1);s;){
            int v=pop(s),p=pc(g.a[u]),q=pc(g.a[v]);if(q<3||score(p,q)<=best)continue;
            U f=g.a[u]&~bit(v),seen=f|bit(u);
            while(f&&!(seen&bit(v))){f=g.hood(f)&~seen;seen|=f;}
            if(seen&bit(v))best=score(p,q);
        }
    return best;
}
constexpr long long T=1000000000LL;
long long low[37],high[37];
struct Rank{
    DB db;long long hist[5]{},tested=0,mxL=-1,mxH=-1;int k,maxn=0;G extremal;
    Rank(int k):k(k){}
    void add(const G &g){
        if(!put(db,g))return;
        int b=g.n-2*g.radius();if(b<0||b>4)throw runtime_error("radius mismatch");
        hist[b]++;maxn=max(maxn,g.n);if(b!=4||k<13)return;
        int leaves=0;for(int i=0;i<g.n;i++)leaves+=pc(g.a[i])==1;
        if(leaves>2)return;
        tested++;long long lo=g.n*T,hi=lo;
        for(int i=0;i<g.n;i++)for(U s=g.a[i]&~(bit(i)-1);s;){
            int p=pc(g.a[i])*pc(g.a[pop(s)]);lo-=2*high[p];hi-=2*low[p];
        }
        if(lo>4*T){cout<<"FAIL rank="<<k<<" S interval numerators "<<lo<<" "<<hi<<" over "<<T;show(g);exit(0);}
        if(hi>4*T)throw runtime_error("inconclusive radical enclosure");
        if(lo>mxL){mxL=lo;extremal=g;}mxH=max(mxH,hi);
    }
    bool probe(G &g,U a,U b,int floorScore){
        Dist d;if(!d.init(g))return false;
        int dg[64];U eligible=0;for(int i=0;i<g.n;i++){dg[i]=pc(g.a[i]);if(dg[i]<6)eligible|=bit(i);}
        for(U s=a&eligible;s;){
            int u=pop(s);U vs=b&eligible&~(bit(u)|g.a[u]);
            if(b&bit(u))vs&=~((bit(u)-1)&a);
            while(vs){int v=pop(vs);
                if(score(1+dg[u],1+dg[v])<floorScore||!d.chord(g.n,u,v))continue;
                g.edge(u,v);if(reduced(g))add(g);g.del(u,v);
            }
        }return true;
    }
    void gen(G &g){
        int f=stableScore(g);probe(g,g.all(),g.all(),f);
        if(f>score(3,6))return;
        auto c=chains(g);
        struct Opt{int i,l;};vector<Opt> viable;
        for(int i=0;i<int(c.size());i++)if(c[i].l>=2){
            for(int l=c[i].l+2;l<=9;l+=2){
                if(l>6&&f>score(3,3))break;
                G h=g;U a=expand(h,c[i],l-c[i].l);
                if(!probe(h,a,l>6?a:h.all(),f))break;
                if(l<=6&&f<=score(3,3))viable.push_back({i,l});
            }
        }
        for(int i=0;i<int(viable.size());i++){
            auto x=viable[i];G h=g;U a=expand(h,c[x.i],x.l-c[x.i].l);
            for(int j=i+1;j<int(viable.size());j++){
                auto y=viable[j];if(x.i==y.i)continue;
                G z=h;U b=expand(z,c[y.i],y.l-c[y.i].l);probe(z,a,b,f);
            }
        }
    }
};
int main(){
    for(int p=1;p<=36;p++){
        long long q=sqrt((long double)T*T/p);
        while((__int128)q*q*p>(__int128)T*T)--q;
        while((__int128)(q+1)*(q+1)*p<=(__int128)T*T)++q;
        low[p]=q;high[p]=q+((__int128)q*q*p!=(__int128)T*T);
    }
    DB prev;string line;while(getline(cin,line)){
        istringstream s(line);G g;s>>g.n;int u,v;while(s>>u>>v)g.edge(u,v);put(prev,g);
    }
    auto st=chrono::steady_clock::now();long long totals[5]{},grand=0,allL=-1,allH=-1;G best;
    for(int k=1;k<=40;k++){
        Rank r(k);
        if(k==2)for(int n=4;n<=6;n++){G g;g.n=n;for(int i=0;i<n;i++)g.edge(i,(i+1)%n);r.probe(g,g.all(),g.all(),0);}
        for(auto &e:prev){G g;g.n=e.second.size()/2;memcpy(g.a,e.second.data(),g.n*sizeof(U));r.gen(g);}
        cout<<"rank "<<k<<" b[0..4]";for(int j=0;j<5;j++){totals[j]+=r.hist[j];cout<<" "<<r.hist[j];}
        cout<<" max_n "<<r.maxn<<" tested "<<r.tested;
        if(r.tested){cout<<" max_S_times_1e9=["<<r.mxL<<","<<r.mxH<<"]";if(r.mxL>allL){allL=r.mxL;best=r.extremal;}allH=max(allH,r.mxH);}
        cout<<" cumulative_sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
        grand+=r.tested;if(r.db.empty()){
            cout<<"EXHAUSTED; totals";for(auto h:totals)cout<<" "<<h;cout<<" tested "<<grand<<" max interval "<<allL<<" "<<allH<<endl;
            if(grand)show(best);
            if(totals[1]!=16||totals[2]!=471||totals[3]!=12587)throw runtime_error("small-b regression");
            break;
        }
        prev.swap(r.db);
    }
}
'''
    (wd/"s.cpp").write_text(code)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(wd/"s.cpp"),"-o",str(wd/"s")],check=True)
    seed = ''.join(' '.join(map(str,row))+'\n' for row in trees)
    try:
        p = subprocess.run([str(wd/"s")],input=seed,text=True,capture_output=True,timeout=277)
        print(p.stdout, p.stderr, flush=True)
        p.check_returncode()
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b'').decode(), "\nTIME LIMIT; only printed complete ranks count.")
```
