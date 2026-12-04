```python
import subprocess, tempfile
from pathlib import Path

# Self-contained: do not rely on files surviving between runs.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using G=array<int,26>;
using Row=array<int,26>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return __builtin_ctz((unsigned)x);}
void edge(G&g,int a,int b){g[a]|=1<<b;g[b]|=1<<a;}
int component(const G&g,int s){
    int seen=s&-s,todo=seen;
    while(todo){int i=lo(todo);todo&=todo-1;int fresh=g[i]&s&~seen;todo|=fresh;seen|=fresh;}
    return seen;
}
bool pm(const G&g,int s){
    if(!s)return true;
    int i=lo(s);s^=1<<i;
    for(int z=s&g[i];z;z&=z-1)if(pm(g,s^(z&-z)))return true;
    return false;
}
struct Canon{
    const G&a;int n;string best;
    void rec(vector<int> p){
        for(;;){
            bool split=false;
            for(int t=0;t<int(p.size());++t){
                vector<int>b;
                for(int c:p){
                    int q[4]={};
                    for(int z=c;z;z&=z-1)q[pc(a[lo(z)]&p[t])]|=z&-z;
                    for(int x:q)if(x)b.push_back(x);
                }
                if(b.size()!=p.size()){p.swap(b);split=true;break;}
            }
            if(!split)break;
        }
        if(int(p.size())==n){
            string s;
            for(int i=0;i<n;++i){
                int m=0;for(int j=0;j<i;++j)if(a[lo(p[i])]&p[j])m|=1<<j;
                s.push_back(char(m>>8));s.push_back(char(m&255));
            }
            if(best.empty()||s<best)best=s;
            return;
        }
        int t=-1;
        for(int i=0;i<int(p.size());++i)if(pc(p[i])>1&&(t<0||pc(p[i])<pc(p[t])))t=i;
        int seen=0;
        for(int z=p[t];z;z&=z-1){
            int i=lo(z);bool twin=false;
            for(int u=seen;u;u&=u-1){int j=lo(u);if(!((a[i]^a[j])&~((1<<i)|(1<<j)))){twin=true;break;}}
            if(twin)continue;
            seen|=1<<i;auto q=p;q[t]^=1<<i;q.insert(q.begin()+t,1<<i);rec(q);
        }
    }
    string key(){rec({(1<<n)-1});return best;}
};
G decode(const string&s){
    G g{};
    for(int i=0;i<int(s.size())/2;++i){
        int m=((unsigned char)s[2*i]<<8)|(unsigned char)s[2*i+1];
        for(;m;m&=m-1)edge(g,i,lo(m));
    }
    return g;
}
unordered_set<string> cores(){
    unordered_set<string> cur{""};
    for(int n=0;n<12;++n){
        unordered_set<string> next;
        for(const auto&s:cur){
            G a=decode(s);int masks[4]={};
            for(int i=0;i<n;++i)masks[pc(a[i])]|=1<<i;
            int avail=((1<<n)-1)^masks[3];
            for(int m=avail;;m=(m-1)&avail){
                int d=pc(m);bool ok=d<=3;
                for(int j=0;ok&&j<d;++j)
                    if(masks[j]&&(j+1<d||(masks[j]&~m)))ok=false;
                if(ok){
                    for(int z=m;z;z&=z-1)a[lo(z)]|=1<<n;
                    a[n]=m;next.insert(Canon{a,n+1,{}}.key());
                    for(int z=m;z;z&=z-1)a[lo(z)]^=1<<n;
                }
                if(!m)break;
            }
        }
        cur.swap(next);cout<<"subcubic "<<n+1<<" "<<cur.size()<<endl;
    }
    return cur;
}
struct Eq{
    Row same{},diff{};
};
// Enforce properness on every edge; enforce exactly two neighbour colours
// at each already cubic vertex. Other vertices have no triple constraint.
struct Free{
    int n,nb[26][3]{},todo=0;Eq init;Row out{};
    Free(const G&g,int nn):n(nn){
        for(int i=0;i<n;++i){
            init.same[i]=1<<i;init.diff[i]=g[i];
            if(pc(g[i])!=3)continue;
            todo|=1<<i;int t=0;for(int z=g[i];z;z&=z-1)nb[i][t++]=lo(z);
        }
    }
    bool rec(const Eq&e,int left){
        if(!left){for(int i=0;i<n;++i)out[i]=lo(e.same[i]);return true;}
        int best=-1,opts=0;
        for(int z=left;z;z&=z-1){
            int i=lo(z),m=0;
            for(int t=0;t<3;++t){
                int a=nb[i][t],b=nb[i][(t+1)%3],c=nb[i][(t+2)%3];
                if(!(e.diff[a]&(1<<b))&&!(e.same[c]&((1<<a)|(1<<b))))m|=1<<t;
            }
            if(!m)return false;
            if(best<0||pc(m)<pc(opts)){best=i;opts=m;if(pc(m)==1)break;}
        }
        for(int z=opts;z;z&=z-1){
            int t=lo(z),a=nb[best][t],b=nb[best][(t+1)%3],c=nb[best][(t+2)%3];
            Eq f=e;int P=e.same[a]|e.same[b],D=e.diff[a]|e.diff[b]|e.same[c];
            for(int y=P;y;y&=y-1){f.same[lo(y)]=P;f.diff[lo(y)]=D;}
            for(int y=D;y;y&=y-1)f.diff[lo(y)]|=P;
            if(rec(f,left^(1<<best)))return true;
        }
        return false;
    }
    bool solve(){return rec(init,todo);}
};
int support4[16][16];
struct Four{
    int nb[26][3];Row out{};
    Four(const G&g){
        for(int i=0;i<26;++i){int t=0;for(int z=g[i];z;z&=z-1)nb[i][t++]=lo(z);}
    }
    bool rec(Row dom){
        bool change;
        do{
            change=false;
            for(int i=0;i<26;++i){
                if(pc(dom[i])==1)for(int j:nb[i])if(dom[i]&dom[j]){
                    dom[j]&=~dom[i];if(!dom[j])return false;change=true;
                }
                for(int t=0;t<3;++t){
                    int a=nb[i][t],b=nb[i][(t+1)%3],c=nb[i][(t+2)%3];
                    int m=dom[a]&support4[dom[b]][dom[c]];
                    if(!m)return false;
                    if(m!=dom[a]){dom[a]=m;change=true;}
                }
            }
        }while(change);
        int v=-1;
        for(int i=0;i<26;++i)if(pc(dom[i])>1&&(v<0||pc(dom[i])<pc(dom[v])))v=i;
        if(v<0){for(int i=0;i<26;++i)out[i]=lo(dom[i]);return true;}
        for(int z=dom[v];z;z&=z-1){Row q=dom;q[v]=z&-z;if(rec(q))return true;}
        return false;
    }
    bool solve(){Row d;d.fill(15);d[0]=1;d[1]=2;return rec(d);}
};
bool valid(const G&g,const Row&c,int n,int check){
    for(int z=check;z;z&=z-1){
        int i=lo(z),m=0;
        for(int y=g[i];y;y&=y-1)m|=1<<c[lo(y)];
        if((m&(1<<c[i]))||(pc(g[i])==3&&pc(m)!=2))return false;
    }
    return true;
}
constexpr int ALL=(1<<26)-1;
using Clock=chrono::steady_clock;
auto start=Clock::now();
double secs(){return chrono::duration<double>(Clock::now()-start).count();}
struct Counts{long long joins=0,covered=0,unsat=0,cuts=0,buckets=0;};
void stats(int d,int done,int total,const Counts&q,bool complete){
    cout<<(complete?"COMPLETE":"PARTIAL")<<" deficit "<<d<<" finished_cores "<<done<<"/"<<total
        <<" core_markgraph_buckets "<<q.buckets<<" joins "<<q.joins<<" prior_four_cut "<<q.covered
        <<" unrestricted_impossible "<<q.unsat<<" new_four_witnesses "<<q.cuts<<endl;
}
void certificate(const G&g,const Row&w){
    cout<<"FOUND edges";for(int i=0;i<26;++i)for(int j=i+1;j<26;++j)if(g[i]&(1<<j))cout<<" "<<i<<","<<j;
    cout<<"\nunrestricted";for(int x:w)cout<<" "<<x;cout<<endl;
    Row c;c.fill(-1);array<unsigned long long,27> hist{};
    auto dfs=[&](auto&&self,int i,int high)->void{
        ++hist[i];if(i==26)return;
        for(int x=0;x<=min(3,high+1);++x){
            c[i]=x;bool ok=true;
            for(int z=g[i];z&&ok;z&=z-1){
                int j=lo(z);if(c[j]==x){ok=false;break;}
                int m=0,seen=0;
                for(int y=g[j];y;y&=y-1){int a=c[lo(y)];if(a>=0){m|=1<<a;++seen;}}
                if(seen==3&&pc(m)!=2)ok=false;
            }
            if(ok)self(self,i+1,max(high,x));c[i]=-1;
        }
    };
    dfs(dfs,0,-1);
    cout<<"proper canonical prefixes with valid completed triples in natural vertex order";
    for(auto x:hist)cout<<" "<<x;cout<<endl;
    if(hist[26]!=0)abort();
}
struct Mark{int F;array<int,5> cap;};
int pairs5[5][5];
struct Bucket{
    G g{};vector<int> u;array<int,5> cap;int mutable_vertices=0;
    Counts&q;vector<Row> cuts;bool stop=false,found=false;
    Bucket(const G&core,const Mark&M,Counts&count):cap(M.cap),q(count){
        ++q.buckets;
        edge(g,0,1);
        int a[]={0,0,1,1,2},b[]={2,3,2,3,3};
        for(int i=0;i<5;++i){
            edge(g,a[i],4+i);edge(g,b[i],4+i);edge(g,4+i,9+i);
            if(cap[i])mutable_vertices|=1<<(9+i);
            for(int j=i+1;j<5;++j)if(M.F&(1<<pairs5[i][j]))edge(g,9+i,9+j);
        }
        for(int i=0;i<12;++i){
            g[14+i]=core[i]<<14;
            if(pc(core[i])<3){u.push_back(14+i);mutable_vertices|=1<<(14+i);}
        }
        stable_sort(u.begin(),u.end(),[&](int i,int j){return pc(g[i])<pc(g[j]);});
    }
    void test(){
        if((q.joins&1023)==0&&secs()>235){stop=true;return;}
        ++q.joins;
        for(const Row&c:cuts)if(valid(g,c,26,mutable_vertices)){++q.covered;return;}
        Free free(g,26);
        if(!free.solve()){++q.unsat;return;}
        if(!valid(g,free.out,26,ALL)||component(g,ALL)!=ALL)abort();
        Four four(g);
        if(!four.solve()){certificate(g,free.out);found=stop=true;return;}
        if(!valid(g,four.out,26,ALL))abort();
        cuts.push_back(four.out);++q.cuts;
    }
    void gen(int t){
        if(t==int(u.size())){test();return;}
        int v=u[t],d=3-pc(g[v]),avail=0,mandatory=0,left=u.size()-t;
        for(int j=0;j<5;++j){
            if(cap[j]>left)return;
            if(cap[j])avail|=1<<j;
            if(cap[j]==left)mandatory|=1<<j;
        }
        for(int m=avail;m&&!stop;m=(m-1)&avail)if(pc(m)==d&&(m&mandatory)==mandatory){
            for(int z=m;z;z&=z-1){int j=lo(z);--cap[j];edge(g,v,9+j);}
            gen(t+1);
            for(int z=m;z;z&=z-1){int j=lo(z);++cap[j];g[v]^=1<<(9+j);g[9+j]^=1<<v;}
        }
    }
};
int main(){
    for(int b=1;b<16;++b)for(int c=1;c<16;++c)
        for(int x=0;x<4;++x)for(int y=0;y<4;++y)for(int z=0;z<4;++z)
            if((b&(1<<y))&&(c&(1<<z))&&pc((1<<x)|(1<<y)|(1<<z))==2)support4[b][c]|=1<<x;
    auto all=cores();
    map<int,vector<string>> live;map<int,int> eligible;map<pair<int,int>,int> bar;
    for(const string&s:all){
        G g=decode(s);int d=0,ports=0;
        for(int i=0;i<12;++i){d+=3-pc(g[i]);if(pc(g[i])<3)ports|=1<<i;}
        if(d>10||pm(g,4095))continue;
        bool ok=true;
        for(int rem=4095;rem;){int cc=component(g,rem);rem^=cc;if(!(cc&ports))ok=false;}
        if(!ok)continue;
        ++eligible[d];
        Free f(g,12);if(!f.solve())continue;
        if(!valid(g,f.out,12,4095))abort();
        int kmin=6;
        for(int x=0;x<4096;++x){
            int k=pc(x);if(k>=kmin)continue;
            int odd=0;
            for(int r=4095^x;r;){int b=component(g,r);r^=b;odd+=pc(b)&1;}
            if(odd>=k+2)kmin=k;
        }
        if(kmin>5)abort();++bar[{d,kmin}];live[d].push_back(s);
    }
    for(auto&[d,n]:eligible){
        cout<<"deficit "<<d<<" eligible_cores "<<n<<" relaxed_feasible "<<live[d].size()<<" by_minimum_barrier";
        for(int k=0;k<=5;++k)cout<<" "<<bar[{d,k}];cout<<endl;
    }
    int t=0;for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)pairs5[i][j]=pairs5[j][i]=t++;
    int autos[4][5]={{0,1,2,3,4},{2,3,0,1,4},{1,0,3,2,4},{3,2,1,0,4}};
    map<int,vector<Mark>> marks;
    for(int F=0;F<1024;++F){
        array<int,5>cap={2,2,2,2,2};bool leader=true;
        for(auto&p:autos){
            int y=0;for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)
                if(F&(1<<pairs5[i][j]))y|=1<<pairs5[p[i]][p[j]];
            if(y<F)leader=false;
        }
        if(!leader)continue;
        for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)if(F&(1<<pairs5[i][j])){--cap[i];--cap[j];}
        if(*min_element(cap.begin(),cap.end())>=0)marks[10-2*pc(F)].push_back({F,cap});
    }
    for(auto&[d,cs]:live){
        sort(cs.begin(),cs.end());Counts q;int done=0;
        for(const string&s:cs){
            G g=decode(s);
            for(const Mark&M:marks[d]){
                Bucket b(g,M,q);b.gen(0);
                if(b.stop||secs()>235){stats(d,done,cs.size(),q,false);return 0;}
            }
            ++done;
        }
        stats(d,done,cs.size(),q,true);
    }
    cout<<"ALL DEFICITS EXHAUSTED"<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="corejoin_",dir=".") as tmp:
    p=Path(tmp).resolve()
    (p/"run.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"run.cpp"),"-o",str(p/"run")],check=True)
    subprocess.run([str(p/"run")],check=True,timeout=265)
```
