```python
from pathlib import Path
import tempfile, subprocess, time

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
using namespace std;
using U=uint32_t;
constexpr int N=20;
U B(int i){return U(1)<<i;}
int pc(U s){return __builtin_popcount(s);}
int first(U s){assert(s);return __builtin_ctz(s);}
template<class F> void bits(U s,F f){while(s){int i=first(s);s&=s-1;f(i);}}
struct G{
    int n=0;U a[N]{};
    U full()const{return B(n)-1;}
    U nb(U s)const{U t=0;bits(s,[&](int i){t|=a[i];});return t;}
    int nv(){assert(n<N);return n++;}
    void add(int i,int j){assert(i!=j && !(a[i]&B(j)));a[i]|=B(j);a[j]|=B(i);}
    void del(int i,int j){assert(a[i]&B(j));a[i]^=B(j);a[j]^=B(i);}
    int subdiv(int i,int j){int x=nv();del(i,j);add(i,x);add(j,x);return x;}
    U low()const{U s=0;for(int i=0;i<n;++i){int d=pc(a[i]);assert(d==2||d==3);if(d==2)s|=B(i);}return s;}
    string g6()const{
        string s(1,char(63+n));int x=0,k=0;
        for(int j=1;j<n;++j)for(int i=0;i<j;++i){
            x=2*x+bool(a[i]&B(j));if(++k==6){s+=char(63+x);k=x=0;}
        }
        if(k)s+=char(63+(x<<(6-k)));return s;
    }
};
template<class F> void edges(const G&g,F f){
    for(int i=0;i<g.n;++i)bits(g.a[i]&~(B(i+1)-1),[&](int j){f(i,j);});
}
struct Balls{
    U b[4][N];int sig[N];
    Balls(const G&g){
        for(int i=0;i<g.n;++i)b[0][i]=B(i)|g.a[i];
        for(int k=1;k<=3;++k)for(int i=0;i<g.n;++i){
            U t=b[k-1][i];bits(g.a[i],[&](int j){t|=b[k-1][j];});b[k][i]=t;
        }
        for(int i=0;i<g.n;++i)sig[i]=(pc(b[1][i])*32+pc(b[2][i]))*32+pc(b[3][i]);
    }
};
struct Paint{
    const G&g;const Balls&z;U w[4]{};
    bool rec(U left,array<U,4> d){
        if(!left)return true;
        U one=0,two=0,three=0;
        for(U s:d){three|=two&s;two|=one&s;one|=s;}
        if(left&~one)return false;
        U t=left&~two;if(!t)t=left&~three;if(!t)t=left;
        int i=first(t);U v=B(i);
        for(int c=0;c<4;++c)if(d[c]&v){
            auto e=d;e[c]&=~z.b[max(0,c-1)][i];
            if(rec(left^v,e)){w[c]|=v;return true;}
        }
        return false;
    }
    bool run(){
        U f=g.full();if(!rec(f,{f,f,f,f}))return false;
        assert((w[0]|w[1]|w[2]|w[3])==f && pc(w[0])+pc(w[1])+pc(w[2])+pc(w[3])==g.n);
        for(int c=0;c<4;++c)bits(w[c],[&](int i){
            U seen=B(i),front=seen;
            for(int k=0;k<max(1,c);++k){front=g.nb(front)&~seen;seen|=front;}
            assert(!(seen&w[c]&~B(i)));
        });
        return true;
    }
};
using Key=array<uint64_t,3>;
struct Hash{size_t operator()(const Key&k)const{
    uint64_t x=(k[0]^0xe7037ed1a0b428dbULL)*0x9e3779b97f4a7c15ULL;
    x=(x^(x>>31)^k[1])*0xbf58476d1ce4e5b9ULL;
    return (x^(x>>27)^k[2])*0x94d049bb133111ebULL;
}};
struct P{int n=0;U s[N]{};};
struct Canon{
    const G&g;bool orbit;
    Key best{},refkey{};bool started=false;int ref[N],par[N*N];
    int find(int i){while(i!=par[i]){par[i]=par[par[i]];i=par[i];}return i;}
    int eid(int i,int j){return min(i,j)*N+max(i,j);}
    void refine(P&p){
        U q[2*N+1];int h=0,t=0;
        for(int i=0;i<p.n;++i)q[t++]=p.s[i];
        while(h<t && p.n<g.n){
            U s=q[h++],odd=0,high=0;
            bits(s,[&](int i){high^=odd&g.a[i];odd^=g.a[i];});
            U mask[4]={~(odd|high),odd&~high,high&~odd,high&odd};
            P r;
            for(int i=0;i<p.n;++i){
                U x=p.s[i];int start=r.n;
                if(!(x&(x-1)))r.s[r.n++]=x;
                else for(U m:mask)if(x&m)r.s[r.n++]=x&m;
                if(r.n>start+1)for(int j=start;j<r.n;++j)q[t++]=r.s[j];
            }
            p=r;
        }
    }
    void visit(P p){
        refine(p);
        if(p.n==g.n){
            Key k{};int id[N],order[N];
            for(int i=0;i<g.n;++i){order[i]=first(p.s[i]);id[order[i]]=i;}
            edges(g,[&](int u,int v){
                int i=id[u],j=id[v];if(i>j)swap(i,j);
                int pos=j*(j-1)/2+i;k[pos>>6]|=1ULL<<(pos&63);
            });
            if(!started){refkey=best=k;copy(order,order+g.n,ref);started=true;}
            else if(k<best)best=k;
            if(orbit && k==refkey)edges(g,[&](int u,int v){
                int i=find(eid(u,v)),j=find(eid(ref[id[u]],ref[id[v]]));par[i]=j;
            });
            return;
        }
        int j=-1,sz=N+1;for(int i=0;i<p.n;++i){
            int k=pc(p.s[i]);if(k>1 && k<sz){j=i;sz=k;}
        }
        U x=p.s[j];for(int i=p.n;i>j;--i)p.s[i]=p.s[i-1];++p.n;
        bits(x,[&](int u){p.s[j]=B(u);p.s[j+1]=x^B(u);visit(p);});
    }
    Canon(const G&G0,const Balls&b,bool o):g(G0),orbit(o){
        if(o)for(int i=0;i<N*N;++i)par[i]=i;
        int idx[N];for(int i=0;i<g.n;++i)idx[i]=i;
        sort(idx,idx+g.n,[&](int i,int j){return b.sig[i]<b.sig[j];});
        P p;
        for(int j=0;j<g.n;++j){
            if(!j || b.sig[idx[j]]!=b.sig[idx[j-1]])p.s[p.n++]=0;
            p.s[p.n-1]|=B(idx[j]);
        }
        visit(p);
    }
};
string fn(char kind,int n){return string(1,kind)+to_string(n)+".bin";}
template<class F> void readg(char kind,int n,F f){
    if(n<(kind=='c'?4:kind=='o'?5:6))return;
    ifstream in(fn(kind,n),ios::binary);assert(in);
    G g;g.n=n;
    while(in.read((char*)g.a,n*sizeof(U)))f(g);
    assert(in.eof() && in.gcount()==0);
}
G pet(){
    G g;g.n=10;for(int i=0;i<5;++i){
        g.add(i,(i+1)%5);g.add(i,i+5);g.add(i+5,(i+2)%5+5);
    }return g;
}
int failures=0;
void check(const G&g,const Balls&b){
    Paint p{g,b};
    if(!p.run()){
        static G P=pet();static Key pk=Canon(P,Balls(P),false).best;
        if(g.n!=10 || Canon(g,b,false).best!=pk){
            cout<<"UNEXPECTED UNSAT graph6 "<<g.g6()<<endl;exit(42);
        }
        ++failures;
    }
}
void save(ofstream&out,const G&g){if(g.n<20){out.write((const char*)g.a,g.n*sizeof(U));assert(out);}}
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void odd(int n){
    long long cnt[3]{};ofstream out(fn('o',n),ios::binary);
    auto emit=[&](G&g,int k){
        assert(pc(g.low())==1);check(g,Balls(g));save(out,g);++cnt[k];
    };
    readg('c',n-1,[&](const G&h){
        Balls b(h);Canon z(h,b,true);bool seen[N*N]{};
        edges(h,[&](int u,int v){
            int k=z.find(z.eid(u,v));if(seen[k])return;seen[k]=true;
            G g=h;g.subdiv(u,v);emit(g,0);
        });
    });
    readg('o',n-2,[&](G g){
        int r=first(g.low()),a=first(g.a[r]),b=first(g.a[r]^B(a)),x=g.nv(),y=g.nv();
        g.del(r,a);g.del(r,b);g.add(x,a);g.add(y,b);g.add(x,r);g.add(y,r);g.add(x,y);emit(g,1);
    });
    readg('o',n-4,[&](G g){
        int r=first(g.low()),a=g.nv(),b=g.nv(),c=g.nv(),d=g.nv();
        g.add(r,a);g.add(a,b);g.add(a,c);g.add(b,c);g.add(b,d);g.add(c,d);emit(g,2);
    });
    cout<<n<<" one-defect "<<cnt[0]+cnt[1]+cnt[2]<<" ("<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<") "<<sec()<<"s"<<endl;
}
void two(int n){
    long long cnt[2]{};ofstream out(fn('t',n),ios::binary);
    auto emit=[&](G&g,int k){
        U d=g.low();assert(pc(d)==2 && (g.a[first(d)]&d));check(g,Balls(g));save(out,g);++cnt[k];
    };
    readg('o',n-1,[&](G g){
        int r=first(g.low()),a=first(g.a[r]);g.subdiv(r,a);emit(g,0);
    });
    readg('o',n-3,[&](G g){
        int r=first(g.low()),a=g.nv(),b=g.nv(),c=g.nv();
        g.add(a,b);g.add(b,c);g.add(c,a);g.add(a,r);emit(g,1);
    });
    cout<<n<<" two-defect "<<cnt[0]+cnt[1]<<" ("<<cnt[0]<<","<<cnt[1]<<") "<<sec()<<"s"<<endl;
}
bool bypass(const G&g,int i,int j){
    U reached=B(i),f=g.a[i]^B(j);
    while(f){if(f&B(j))return true;reached|=f;f=g.nb(f)&~reached;}return false;
}
int census[]={0,0,1,2,5,19,85,509,4060,41301,510489};
void cubic(int n){
    ofstream out(fn('c',n),ios::binary);unordered_set<Key,Hash> seen;seen.reserve(census[n/2]);
    long long cnt[3]{};
    auto emit=[&](G&g,int k){
        Balls b(g);
        if(k==0 && n>4){
            auto score=[&](int i,int j){
                int a=b.sig[i],c=b.sig[j];return make_pair(min(a,c),max(a,c));
            };
            auto s=score(n-2,n-1);
            for(int i=0;i<n;++i){
                U t=g.a[i]&~(B(i+1)-1);
                while(t){int j=first(t);t&=t-1;if(score(i,j)<s && bypass(g,i,j))return;}
            }
        }
        Key key=Canon(g,b,false).best;
        if(!seen.insert(key).second)return;
        assert(!g.low());check(g,b);save(out,g);++cnt[k];
    };
    if(n==4){G g;g.n=4;for(int j=1;j<4;++j)for(int i=0;i<j;++i)g.add(i,j);emit(g,0);}
    readg('c',n-2,[&](const G&h){
        int m=0,nt=0;int u[30],v[30];U tm[30]{},tri[N][N]{};
        for(int i=0;i<h.n;++i)bits(h.a[i]&~(B(i+1)-1),[&](int j){
            bits(h.a[i]&h.a[j]&~(B(j+1)-1),[&](int k){
                U z=B(nt++);tri[i][j]|=z;tri[j][k]|=z;tri[i][k]|=z;
            });
        });
        edges(h,[&](int a,int b){u[m]=a;v[m]=b;tm[m++]=tri[a][b];});
        for(int i=0;i<m;++i)for(int j=0;j<i;++j){
            if((tm[i]|tm[j])!=B(nt)-1 || u[i]==u[j]||u[i]==v[j]||v[i]==u[j]||v[i]==v[j])continue;
            G g=h;int x=g.subdiv(u[i],v[i]),y=g.subdiv(u[j],v[j]);g.add(x,y);emit(g,0);
        }
        for(int i=0;i<h.n;++i){
            G g=h;int a=first(g.a[i]),b=first(g.a[i]^B(a)),x=g.nv(),y=g.nv();
            g.del(i,a);g.del(i,b);g.add(x,a);g.add(y,b);g.add(i,x);g.add(i,y);g.add(x,y);
            bool diamond=false;edges(g,[&](int j,int k){if(pc(g.a[j]&g.a[k])>=2)diamond=true;});
            if(!diamond)emit(g,1);
        }
    });
    readg('t',n-2,[&](G g){
        U d=g.low();int a=first(d),b=first(d^B(a)),x=g.nv(),y=g.nv();
        g.del(a,b);g.add(a,x);g.add(a,y);g.add(b,x);g.add(b,y);g.add(x,y);emit(g,2);
    });
    cout<<n<<" cubic "<<seen.size()<<" ("<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<") "<<sec()<<"s"<<endl;
    assert(seen.size()==size_t(census[n/2]));
}
int main(){
    for(int n=4;n<=20;++n){if(n%2)odd(n);else{cubic(n);two(n);}}
    cout<<"Petersen failures: "<<failures<<endl;assert(failures==1);
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    work = Path(name)
    (work / "c.cpp").write_text(src)
    subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "c.cpp", "-o", "c"],
                   cwd=work, check=True)
    subprocess.run(["./c"], cwd=work, check=True)
```
