```python
import os, tempfile, subprocess, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="packing20-", dir=".")).resolve()
print("work:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
constexpr int N=20;
U bit(int i){return 1u<<i;}
int pop(U x){return __builtin_popcount(x);}
int lo(U x){assert(x);return __builtin_ctz(x);}
template<class F> void each(U x,F f){while(x){int i=lo(x);x&=x-1;f(i);}}
struct G{
    int n=0; U a[N]{};
    void add(int i,int j){assert(i!=j && !(a[i]&bit(j)));a[i]|=bit(j);a[j]|=bit(i);}
    void del(int i,int j){assert(a[i]&bit(j));a[i]^=bit(j);a[j]^=bit(i);}
    int nv(){assert(n<N);return n++;}
    int subdiv(int i,int j){int x=nv();del(i,j);add(i,x);add(j,x);return x;}
    U full()const{return bit(n)-1;}
    U nb(U s)const{U t=0;each(s,[&](int i){t|=a[i];});return t;}
    U defects()const{U s=0;for(int i=0;i<n;++i)if(pop(a[i])==2)s|=bit(i);return s;}
    string g6()const{
        string s(1,char(63+n));int x=0,k=0;
        for(int j=1;j<n;++j)for(int i=0;i<j;++i){
            x=2*x+bool(a[i]&bit(j));if(++k==6){s+=char(63+x);k=x=0;}
        }
        if(k)s+=char(63+(x<<(6-k)));return s;
    }
};
template<class F> void edges(const G&g,F f){
    for(int i=0;i<g.n;++i)each(g.a[i]&~(bit(i+1)-1),[&](int j){f(i,j);});
}
struct Balls{
    U b[5][N]{};int sig[N]{};
    Balls(const G&g){
        for(int i=0;i<g.n;++i)b[1][i]=bit(i)|g.a[i];
        for(int k=2;k<=4;++k)for(int i=0;i<g.n;++i){
            U t=b[k-1][i];each(g.a[i],[&](int j){t|=b[k-1][j];});b[k][i]=t;
        }
        for(int i=0;i<g.n;++i)sig[i]=(pop(b[2][i])*32+pop(b[3][i]))*32+pop(b[4][i]);
    }
};
struct Paint{
    const G&g;const Balls&b;
    U w[4]{};
    bool rec(U left,array<U,4> d){
        if(!left)return true;
        U one=0,two=0,three=0;
        for(U z:d){three|=two&z;two|=one&z;one|=z;}
        if(left&~one)return false;
        U t=left&~two;if(!t)t=left&~three;if(!t)t=left;
        int i=lo(t);U v=bit(i);
        for(int c=0;c<4;++c)if(d[c]&v){
            auto e=d;e[c]&=~b[max(1,c)][i];
            if(rec(left^v,e)){w[c]|=v;return true;}
        }
        return false;
    }
    bool run(){
        U f=g.full();
        if(!rec(f,{f,f,f,f}))return false;
        assert((w[0]|w[1]|w[2]|w[3])==f && pop(w[0])+pop(w[1])+pop(w[2])+pop(w[3])==g.n);
        // Independent, fresh BFS on the original adjacency, including paths through other classes.
        for(int c=0;c<4;++c)each(w[c],[&](int i){
            U seen=bit(i),front=seen;
            for(int k=0;k<max(1,c);++k){front=g.nb(front)&~seen;seen|=front;}
            assert(!(seen&w[c]&~bit(i)));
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
struct P{int n=0;U s[N];};
struct Canon{
    const G&g;bool orbit;
    Key best{},first{};bool started=false;int ref[N]{},par[N*N]{};
    int find(int i){while(i!=par[i]){par[i]=par[par[i]];i=par[i];}return i;}
    int eid(int i,int j){return min(i,j)*N+max(i,j);}
    void refine(P&p){
        U q[3*N+4];int h=0,t=0;
        for(int i=0;i<p.n;++i)q[t++]=p.s[i];
        while(h<t && p.n<g.n){
            U s=q[h++],odd=0,high=0;
            each(s,[&](int i){high^=odd&g.a[i];odd^=g.a[i];});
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
            for(int i=0;i<g.n;++i){order[i]=lo(p.s[i]);id[order[i]]=i;}
            edges(g,[&](int u,int v){
                int i=id[u],j=id[v];if(i>j)swap(i,j);
                int pos=j*(j-1)/2+i;k[pos>>6]|=1ULL<<(pos&63);
            });
            if(!started){first=best=k;copy(order,order+g.n,ref);started=true;}
            else if(k<best)best=k;
            if(orbit && k==first)edges(g,[&](int u,int v){
                int i=find(eid(u,v)),j=find(eid(ref[id[u]],ref[id[v]]));par[i]=j;
            });
            return;
        }
        int j=-1,sz=N+1;for(int i=0;i<p.n;++i){
            int k=pop(p.s[i]);if(k>1 && k<sz){j=i;sz=k;}
        }
        U x=p.s[j];for(int i=p.n;i>j;--i)p.s[i]=p.s[i-1];++p.n;
        each(x,[&](int u){p.s[j]=bit(u);p.s[j+1]=x^bit(u);visit(p);});
    }
    Canon(const G&G0,const Balls&b,bool o):g(G0),orbit(o){
        if(o)for(int i=0;i<N*N;++i)par[i]=i;
        int idx[N];for(int i=0;i<g.n;++i)idx[i]=i;
        sort(idx,idx+g.n,[&](int i,int j){return b.sig[i]<b.sig[j];});
        P p;
        for(int j=0;j<g.n;++j){
            if(!j || b.sig[idx[j]]!=b.sig[idx[j-1]])p.s[p.n++]=0;
            p.s[p.n-1]|=bit(idx[j]);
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
long long nfail=0;
void check(const G&g,const Balls&b){
    Paint p{g,b};
    if(!p.run()){
        static G P=pet();static Key pk=Canon(P,Balls(P),false).best;
        if(g.n!=10 || Canon(g,b,false).best!=pk){
            cout<<"UNEXPECTED UNSAT graph6 "<<g.g6()<<endl;exit(42);
        }
        ++nfail;
    }
}
void save(ofstream&out,const G&g){out.write((const char*)g.a,g.n*sizeof(U));assert(out);}
void odd(int n){
    long long cnt[3]{};ofstream out(fn('o',n),ios::binary);
    auto emit=[&](G&g,int k){
        assert(pop(g.defects())==1);check(g,Balls(g));save(out,g);++cnt[k];
    };
    readg('c',n-1,[&](const G&h){
        Balls b(h);Canon z(h,b,true);bool seen[N*N]{};
        edges(h,[&](int u,int v){
            int k=z.find(z.eid(u,v));if(seen[k])return;seen[k]=true;
            G g=h;g.subdiv(u,v);emit(g,0);
        });
    });
    readg('o',n-2,[&](G g){
        int r=lo(g.defects()),a=lo(g.a[r]),b=lo(g.a[r]^bit(a)),x=g.nv(),y=g.nv();
        g.del(r,a);g.del(r,b);g.add(x,a);g.add(y,b);g.add(x,r);g.add(y,r);g.add(x,y);emit(g,1);
    });
    readg('o',n-4,[&](G g){
        int r=lo(g.defects()),a=g.nv(),b=g.nv(),c=g.nv(),d=g.nv();
        g.add(r,a);g.add(a,b);g.add(a,c);g.add(b,c);g.add(b,d);g.add(c,d);emit(g,2);
    });
    cout<<n<<" one-defect "<<cnt[0]+cnt[1]+cnt[2]<<" ("<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<")"<<endl;
}
void two(int n){
    long long cnt[2]{};ofstream out(fn('t',n),ios::binary);
    auto emit=[&](G&g,int k){
        U d=g.defects();assert(pop(d)==2 && (g.a[lo(d)]&d));check(g,Balls(g));save(out,g);++cnt[k];
    };
    readg('o',n-1,[&](G g){
        int r=lo(g.defects()),a=lo(g.a[r]);g.subdiv(r,a);emit(g,0);
    });
    readg('o',n-3,[&](G g){
        int r=lo(g.defects()),a=g.nv(),b=g.nv(),c=g.nv();
        g.add(a,b);g.add(b,c);g.add(c,a);g.add(a,r);emit(g,1);
    });
    cout<<n<<" two-defect "<<cnt[0]+cnt[1]<<" ("<<cnt[0]<<","<<cnt[1]<<")"<<endl;
}
bool bypass(const G&g,int i,int j){
    U reached=bit(i),f=g.a[i]^bit(j);
    while(f){if(f&bit(j))return true;reached|=f;f=g.nb(f)&~reached;}return false;
}
int census[]={0,0,1,2,5,19,85,509,4060,41301,510489};
void cubic(int n){
    ofstream out(fn('c',n),ios::binary);unordered_set<Key,Hash> seen;seen.reserve(census[n/2]);
    long long cnt[3]{};
    auto emit=[&](G&g,int k){
        Balls b(g);
        if(k==0 && n>4){
            // New edge has a connected, simple inverse. Discard only if a better nonbridge exists.
            auto score=[&](int i,int j){
                int a=b.sig[i],c=b.sig[j];return make_pair(min(a,c),max(a,c));
            };
            auto s=score(n-2,n-1);
            for(int i=0;i<n;++i){
                U t=g.a[i]&~(bit(i+1)-1);
                while(t){int j=lo(t);t&=t-1;if(score(i,j)<s && bypass(g,i,j))return;}
            }
        }
        Key key=Canon(g,b,false).best;
        if(!seen.insert(key).second)return;
        check(g,b);save(out,g);++cnt[k];
    };
    if(n==4){G g;g.n=4;for(int j=1;j<4;++j)for(int i=0;i<j;++i)g.add(i,j);emit(g,0);}
    readg('c',n-2,[&](const G&h){
        int m=0,nt=0;int u[30],v[30];U tm[30]{},tri[N][N]{};
        for(int i=0;i<h.n;++i)each(h.a[i]&~(bit(i+1)-1),[&](int j){
            each(h.a[i]&h.a[j]&~(bit(j+1)-1),[&](int k){
                U z=bit(nt++);tri[i][j]|=z;tri[j][k]|=z;tri[i][k]|=z;
            });
        });
        edges(h,[&](int a,int b){u[m]=a;v[m]=b;tm[m++]=tri[a][b];});
        for(int i=0;i<m;++i)for(int j=0;j<i;++j){
            if((tm[i]|tm[j])!=bit(nt)-1 || u[i]==u[j]||u[i]==v[j]||v[i]==u[j]||v[i]==v[j])continue;
            G g=h;int x=g.subdiv(u[i],v[i]),y=g.subdiv(u[j],v[j]);g.add(x,y);emit(g,0);
        }
        for(int i=0;i<h.n;++i){
            G g=h;int a=lo(g.a[i]),b=lo(g.a[i]^bit(a)),x=g.nv(),y=g.nv();
            g.del(i,a);g.del(i,b);g.add(x,a);g.add(y,b);g.add(i,x);g.add(i,y);g.add(x,y);
            bool diamond=false;edges(g,[&](int j,int k){if(pop(g.a[j]&g.a[k])>=2)diamond=true;});
            if(!diamond)emit(g,1);
        }
    });
    readg('t',n-2,[&](G g){
        U d=g.defects();int a=lo(d),b=lo(d^bit(a)),x=g.nv(),y=g.nv();
        g.del(a,b);g.add(a,x);g.add(a,y);g.add(b,x);g.add(b,y);g.add(x,y);emit(g,2);
    });
    cout<<n<<" cubic "<<seen.size()<<" ("<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<")"<<endl;
    assert(seen.size()==size_t(census[n/2]));
}
int main(int argc,char**argv){
    for(int n=atoi(argv[1]);n<=atoi(argv[2]);++n){
        if(n%2)odd(n);else{cubic(n);two(n);}
    }
    cout<<"Petersen failures this range: "<<nfail<<endl;
}
'''
(work/"census.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","census.cpp","-o","census"],cwd=work,check=True)
t=time.monotonic()
subprocess.run(["./census","4","20"],cwd=work,check=True)
print("seconds:",round(time.monotonic()-t,2))
```
