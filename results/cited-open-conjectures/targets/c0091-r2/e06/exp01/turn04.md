```python
# Self-contained: do not rely on files surviving between runs.
from pathlib import Path
import subprocess, tempfile

source = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <cstring>
using namespace std;
using U=uint32_t; using L=uint64_t;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
U B(int i){return 1u<<i;}
#define EACH(i,m) for(U rem##i=(m);rem##i;rem##i&=rem##i-1) for(int i=lo(rem##i),once##i=1;once##i;once##i=0)
struct G{
    int n=0; U a[22]{};
    void add(int i,int j){a[i]|=B(j);a[j]|=B(i);}
    void del(int i,int j){a[i]&=~B(j);a[j]&=~B(i);}
    U nbr(U s)const{U r=0;EACH(i,s)r|=a[i];return r;}
};
struct E{int x,y;};
vector<E> edges(const G&g){
    vector<E> es;for(int i=0;i<g.n;i++)EACH(j,g.a[i]&~(B(i+1)-1))es.push_back({i,j});return es;
}
U code(int op,E e,E f={0,0}){return (op<<20)|(e.x<<15)|(e.y<<10)|(f.x<<5)|f.y;}
G make(const G&p,U c){
    G g=p;int op=c>>20,x=(c>>15)&31,y=(c>>10)&31,s=(c>>5)&31,t=c&31,n=p.n;
    g.del(x,y);
    if(!op){
        g.n+=2;g.del(s,t);g.add(n,x);g.add(n,y);g.add(n+1,s);g.add(n+1,t);g.add(n,n+1);
    }else{
        g.n+=op==1?4:6;
        g.add(n,n+2);g.add(n,n+3);g.add(n+1,n+2);g.add(n+1,n+3);g.add(n+2,n+3);
        if(op==1){g.add(x,n);g.add(y,n+1);}
        else{g.add(n,n+4);g.add(n+1,n+4);g.add(n+4,n+5);g.add(n+5,x);g.add(n+5,y);}
    }
    return g;
}
vector<L> cycles(const G&g,const vector<E>&es){
    int id[22][22],h=g.n;vector<L> cs;
    for(int i=0;i<(int)es.size();i++){auto [x,y]=es[i];id[x][y]=id[y][x]=i;}
    for(int r=0;r<g.n&&h>3;r++){
        int dep[22],par[22],q[22],b=0,t=0;
        fill(dep,dep+g.n,-1);q[t++]=r;dep[r]=0;par[r]=-1;
        while(b<t){
            int x=q[b++];if(2*dep[x]>=h)continue;
            EACH(y,g.a[x]){
                if(dep[y]<0){q[t++]=y;dep[y]=dep[x]+1;par[y]=x;}
                else if(par[x]!=y)h=min(h,dep[x]+dep[y]+1);
            }
        }
    }
    for(int r=0;r<g.n;r++){
        auto walk=[&](auto&&self,int x,int first,int d,U used,L m)->void{
            if(d==h-1){
                if(x>first&&(g.a[x]&B(r)))cs.push_back(m|(1ull<<id[x][r]));return;
            }
            EACH(y,g.a[x]&~used)self(self,y,first,d+1,used|B(y),m|(1ull<<id[x][y]));
        };
        U small=B(r+1)-1;
        EACH(y,g.a[r]&~small)walk(walk,y,y,1,small|B(y),1ull<<id[r][y]);
    }
    if(cs.empty())abort();return cs;
}
template<class F> void children(const G&p,int op,F&&emit){
    auto es=edges(p);
    if(op){for(E e:es)emit(code(op,e));return;}
    for(int v=0;v<p.n;v++){
        int x=lo(p.a[v]),y=lo(p.a[v]&~B(x));emit(code(0,{v,x},{v,y}));
    }
    for(auto [a,b]:es){
        U t=p.a[a]&p.a[b];if(pc(t)!=2)continue;
        int i=lo(t),j=lo(t&~B(i));if(p.a[i]&B(j))continue;U ab=B(a)|B(b);
        emit(code(0,{i,lo(p.a[i]&~ab)},{j,lo(p.a[j]&~ab)}));
    }
    auto cs=cycles(p,es);int h=__builtin_popcountll(cs[0]);
    L first=cs[0],done=0,all=(1ull<<es.size())-1;
    while(first){
        int i=__builtin_ctzll(first);L bi=1ull<<i;first^=bi;done|=bi;
        L ok=all&~done;for(L c:cs)if(!(c&bi))ok&=c;if(!ok)continue;
        E e=es[i];U near=B(e.x)|B(e.y);
        for(int k=0;k<h-3;k++)near|=p.nbr(near);
        while(ok){int j=__builtin_ctzll(ok);ok&=ok-1;E f=es[j];
            if(!(near&(B(f.x)|B(f.y))))emit(code(0,e,f));}
    }
}
vector<E> ports(const G&p){
    auto es=edges(p);auto cs=cycles(p,es);if(__builtin_popcountll(cs[0])!=3)return es;
    L ok=cs[0];for(L c:cs)ok&=c;vector<E> r;
    while(ok){int i=__builtin_ctzll(ok);ok&=ok-1;r.push_back(es[i]);}return r;
}
U mix(U x){x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);}
L wide(L x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
L inv(const G&g,U*c){
    U r[22],s[22],d[22];int adj[22][3];
    for(int i=0;i<g.n;i++){
        U z=g.a[i];int x=lo(z);z&=z-1;int y=lo(z),w=lo(z&(z-1));
        adj[i][0]=x;adj[i][1]=y;adj[i][2]=w;
        U b=g.a[x]|g.a[y]|g.a[w];r[i]=b|g.a[i];c[i]=pc(r[i])*8+pc(b&g.a[i]);
    }
    for(int k=0;k<3;k++){
        for(int i=0;i<g.n;i++){auto a=adj[i];s[i]=r[a[0]]|r[a[1]]|r[a[2]];c[i]=c[i]*23+pc(s[i]);}
        memcpy(r,s,g.n*sizeof(U));
    }
    for(int i=0;i<g.n;i++)c[i]=mix(c[i]);
    for(int k=0;k<4;k++){
        for(int i=0;i<g.n;i++){auto a=adj[i];d[i]=mix(c[i]*59u+c[a[0]]+c[a[1]]+c[a[2]]);}
        memcpy(c,d,g.n*sizeof(U));
    }
    L h=0;for(int i=0;i<g.n;i++)h+=wide(c[i]);return h;
}
bool iso(const G&g,const G&t,const U*c,const U*d){
    U poss[22];int n=g.n;
    for(int i=0;i<n;i++){U s=0;for(int j=0;j<n;j++)if(c[i]==d[j])s|=B(j);if(!s)return false;poss[i]=s;}
    auto rec=[&](auto&&self,U left,U free,const U*opts)->bool{
        if(!left)return true;int best=-1,sz=23;U p=0;
        for(U m=left;m;m&=m-1){int i=lo(m);U s=opts[i]&free;int k=pc(s);
            if(k<sz){best=i;sz=k;p=s;if(k<=1)break;}}
        left^=B(best);
        for(U m=p;m;m&=m-1){int j=lo(m);U next[22],f=free^B(j);bool good=true;
            for(U b=left;b;b&=b-1){int i=lo(b);U allow=(g.a[best]&B(i))?t.a[j]:~t.a[j];
                if(!(next[i]=opts[i]&f&allow)){good=false;break;}}
            if(good&&self(self,left,f,next))return true;
        }return false;
    };
    return rec(rec,B(n)-1,B(n)-1,poss);
}
bool valid(const G&g,int n){
    if(g.n!=n)return false;U all=B(n)-1;
    for(int i=0;i<n;i++){
        if(pc(g.a[i])!=3||(g.a[i]&(B(i)|~all)))return false;
        EACH(j,g.a[i])if(!(g.a[j]&B(i)))return false;
    }
    U b=1,s=1;while(b){b=g.nbr(b)&~s;s|=b;}return s==all;
}
string g6(const G&g){
    string s(1,char(63+g.n));int k=0,b=0;
    for(int j=1;j<g.n;j++)for(int i=0;i<j;i++){
        b=b*2+bool(g.a[i]&B(j));if(++k==6){s+=char(63+b);b=k=0;}
    }
    if(k)s+=char(63+(b<<(6-k)));return s;
}
bool checked_H(const G&g){
    static const int ed[][2]={{0,3},{0,4},{0,5},{1,3},{1,4},{1,6},{2,3},{2,5},{2,6},{5,6}};
    for(int a=0;a<g.n;a++)EACH(b,g.a[a]){
        U cc=g.a[a]&g.a[b]&~(B(b+1)-1);
        EACH(c,cc){
            U tri=B(a)|B(b)|B(c);int x=lo(g.a[a]&~tri),y=lo(g.a[b]&~tri),z=lo(g.a[c]&~tri);
            U ext=B(x)|B(y)|B(z);
            if(pc(ext)!=3||(g.a[x]&(B(y)|B(z)))!=(B(y)|B(z)))continue;
            U q=g.a[y]&g.a[z]&~(ext|tri);if(!q)continue;
            int p[]={y,z,a,x,lo(q),b,c};U u=0;
            for(int i:p)u|=B(i);if(pc(u)!=7)abort();
            for(auto&e:ed)if(!(g.a[p[e[0]]]&B(p[e[1]])))abort();
            return true;
        }
    }
    return false;
}
struct Solver{
    int n,ns[22][3],other[22][3][2],seed[3],pins=2,ans[22];U col[22]{};
    Solver(const G&g):n(g.n){
        seed[0]=0;seed[1]=lo(g.a[0]);
        for(int i=0;i<n;i++){int t=0;EACH(j,g.a[i]){
            ns[i][t]=j;U m=g.a[j]&~B(i);
            other[i][t][0]=lo(m);other[i][t][1]=lo(m&(m-1));++t;
            if(pins==2&&(g.a[i]&g.a[j])){seed[0]=i;seed[1]=j;seed[2]=lo(g.a[i]&g.a[j]);pins=3;}
        }}
    }
    bool rec(U left,const U*d,int used,int level){
        if(!left){for(int i=0;i<n;i++)ans[i]=lo(col[i]);return true;}
        int v=-1;
        if(level<pins)v=seed[level];
        else{int best=99;for(U m=left;m;m&=m-1){int i=lo(m),k=pc(d[i]);if(k<best){best=k;v=i;if(k==1)break;}}}
        left^=B(v);U choices=d[v]&(B(used+1)-1);
        while(choices){
            U c=choices&-choices;choices^=c;col[v]=c;U e[22];memcpy(e,d,n*sizeof(U));bool ok=true;
            for(int t=0;t<3&&ok;t++){
                int j=ns[v][t];if(!col[j]&&!(e[j]&=~c)){ok=false;break;}
                int a=other[v][t][0],b=other[v][t][1];
                if(col[a]&&col[b])ok=(pc(c|col[a]|col[b])==2);
                else if(col[a]||col[b]){if(!col[a])swap(a,b);ok=bool(e[b]&=((col[a]==c)?~c:(col[a]|c)));}
            }
            if(ok&&rec(left,e,used+(c==B(used)),level+1))return true;
        }
        col[v]=0;return false;
    }
    bool solve(int k){fill(col,col+n,0u);U d[22];fill(d,d+n,B(k)-1);return rec(B(n)-1,d,0,0);}
};
bool witness(const G&g,const int*c,int k){
    for(int i=0;i<g.n;i++)if(c[i]<0||c[i]>=k)return false;
    for(int i=0;i<g.n;i++){U s=0;EACH(j,g.a[i]){if(c[j]==c[i])return false;s|=B(c[j]);}if(pc(s)!=2)return false;}
    return true;
}
struct Stats{
    int h=0,four=0,five=0,more=0,none=0;
    void scan(const G&g){
        if(checked_H(g)){++h;return;}
        Solver s(g);
        if(s.solve(4)){if(!witness(g,s.ans,4))abort();++four;return;}
        bool f=s.solve(5);int k=f?5:g.n;
        if(f||s.solve(k)){
            if(!witness(g,s.ans,k))abort();if(f)++five;else ++more;
            cout<<"CANDIDATE "<<g6(g)<<" k "<<k<<" colours";for(int i=0;i<g.n;i++)cout<<" "<<s.ans[i];cout<<endl;
        }else{
            ++none;if(none<=50)cout<<"no palette without H "<<g6(g)<<endl;
        }
    }
    void show(){cout<<" four="<<four<<" embedded-H="<<h<<" five="<<five<<" larger="<<more<<" unrestricted-reject-without-H="<<none;}
};
const int expected[]={0,0,1,2,5,19,85,509,4060,41301,510489,7319447};
struct Ref{int base;U op;int next;U tag;};
int main(){
    vector<G> levels[12];G k;k.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)k.add(i,j);
    levels[2].push_back(k);auto t=chrono::steady_clock::now();
    for(int n=6;n<=22;n+=2){
        int goal=expected[n/2];vector<G> bases;
        vector<Ref> reps;reps.reserve(goal);int nb=1;while(nb<goal)nb*=2;vector<int> head(nb,-1);
        if(n<22)levels[n/2].reserve(goal);
        Stats stats;L attempts=0;int id=-1;
        auto emit=[&](U op){
            ++attempts;G g=make(bases[id],op);U c[22],d[22];L h=inv(g,c);
            int b=U(h)&(nb-1);U tag=h>>32;
            for(int j=head[b];j>=0;j=reps[j].next){
                auto r=reps[j];if(r.tag!=tag)continue;G t=make(bases[r.base],r.op);
                if(inv(t,d)==h && iso(g,t,c,d))return;
            }
            if(!valid(g,n))abort();
            reps.push_back({id,op,head[b],tag});head[b]=reps.size()-1;
            if(n<22)levels[n/2].push_back(g);
            if(n>=18)stats.scan(g);
            if(n==22 && reps.size()%1000000==0){
                cout<<"prefix "<<reps.size();stats.show();cout<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
            }
        };
        for(int op=0;op<3;op++)if(n-2-2*op>=4)
            for(const G&p:levels[(n-2-2*op)/2]){bases.push_back(p);++id;children(p,op,emit);}
        for(int a=4,b=n-6;a<=b;a+=2,b-=2){
            const auto &xs=levels[a/2],&ys=levels[b/2];vector<vector<E>> yp;
            for(const G&y:ys)yp.push_back(ports(y));
            for(int i=0;i<(int)xs.size();i++){
                auto xp=ports(xs[i]);if(xp.empty())continue;
                for(int j=(a==b?i:0);j<(int)ys.size();j++)if(!yp[j].empty()){
                    G p=xs[i];p.n+=b;for(int v=0;v<b;v++)p.a[a+v]=ys[j].a[v]<<a;
                    bases.push_back(p);++id;
                    for(E e:xp)for(E f:yp[j])emit(code(0,e,{a+f.x,a+f.y}));
                }
            }
        }
        cout<<"n="<<n<<" classes="<<reps.size()<<" expected="<<goal<<" generated="<<attempts;
        if(n>=18)stats.show();cout<<" elapsed="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
        if((int)reps.size()!=goal)return 2;
        if(n>=18 && stats.four+stats.h+stats.five+stats.more+stats.none!=goal)return 3;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="cubic-") as tmp:
    w = Path(tmp)
    (w/"c.cpp").write_text(source)
    subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "c.cpp", "-o", "c"], cwd=w, check=True)
    subprocess.run(["./c"], cwd=w, check=True)
```
