```python
from pathlib import Path
from tempfile import mkdtemp
from subprocess import run
from functools import cache
from math import comb, factorial

work = Path(mkdtemp(prefix="arm17-", dir=".")).resolve()
print("workspace", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
constexpr int N=18;
using Row=array<int,N>;
using Edge=pair<int,int>;
int bit(int x){return 1<<x;}
int low(int x){return __builtin_ctz((unsigned)x);}
int pop(int x){return __builtin_popcount((unsigned)x);}
struct G{
    int n=0; Row a{};
    void add(int i,int j){assert(i!=j && !(a[i]&bit(j)));a[i]|=bit(j);a[j]|=bit(i);}
    void del(int i,int j){assert(a[i]&bit(j));a[i]^=bit(j);a[j]^=bit(i);}
    vector<Edge> edges()const{
        vector<Edge> e;for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)
            if(a[i]&bit(j))e.emplace_back(i,j);return e;
    }
    int subdiv(Edge e){int p=n++;auto [i,j]=e;del(i,j);add(i,p);add(j,p);return p;}
};
struct Part{int k=0;Row c{};};
struct Canon{
    const G& g; bool save; string best; vector<Row> labs;
    void rec(Part p,int activate){
        int q[4*N],l=0,h=1;q[0]=activate;
        while(l<h && p.k<g.n){
            int s=q[l++],one=0,two=0,three=0;
            while(s){int v=low(s);s&=s-1;int a=g.a[v];
                three|=two&a;two|=one&a;one|=a;}
            int f[4]={~one,one&~two,two&~three,three};
            int old=p.k;
            for(int i=0;i<old;++i){
                int c=p.c[i];if(!(c&(c-1)))continue;
                int t[4],m=0;for(int a:f)if(a&c)t[m++]=a&c;
                if(m<=1)continue;
                p.c[i]=t[0];q[h++]=t[0];
                for(int j=1;j<m;++j){p.c[p.k++]=t[j];q[h++]=t[j];}
            }
        }
        if(p.k==g.n){
            Row ord{},pos{};for(int i=0;i<g.n;++i){ord[i]=low(p.c[i]);pos[ord[i]]=i;}
            string key;key.reserve(3*g.n);
            for(int i=0;i<g.n;++i){int s=g.a[ord[i]],a=0;
                while(s){a|=bit(pos[low(s)]);s&=s-1;}
                key+=char(a>>16);key+=char(a>>8);key+=char(a);}
            if(best.empty()||key<best){best=key;if(save)labs.clear();}
            if(save&&key==best)labs.push_back(ord);
            return;
        }
        int j=-1,m=N+1;
        for(int i=0;i<p.k;++i){int k=pop(p.c[i]);if(k>1&&k<m){j=i;m=k;}}
        for(int s=p.c[j];s;s&=s-1){
            int b=s&-s;Part z=p;z.c[j]=b;z.c[z.k++]=p.c[j]^b;rec(z,b);
        }
    }
    Canon(const G& G0,bool save0):g(G0),save(save0){
        Part p;p.c[p.k++]=bit(g.n)-1;rec(p,p.c[0]);
    }
    vector<Edge> reps()const{
        assert(!labs.empty());vector<Edge> v;auto es=g.edges();
        for(auto [i,j]:es){
            bool ok=true;
            int x=find(labs[0].begin(),labs[0].begin()+g.n,i)-labs[0].begin();
            int y=find(labs[0].begin(),labs[0].begin()+g.n,j)-labs[0].begin();
            for(auto& lab:labs){
                int a=lab[x],b=lab[y];if(a>b)swap(a,b);
                if(Edge(a,b)<Edge(i,j)){ok=false;break;}
            }
            if(ok)v.emplace_back(i,j);
        }
        return v;
    }
};
G unite(const G& a,const G& b){
    G c=a;c.n+=b.n;for(auto [i,j]:b.edges())c.add(i+a.n,j+a.n);return c;
}
vector<G> K[N],A[N];
int main(){
    ofstream data("arms.txt");uint64_t fact=1;
    for(int n=1;n<=17;++n){
        fact*=n;if(n<4)continue;
        if(n%2==0){
            set<string> seen;
            auto emit=[&](G c){assert(c.n==n);if(seen.insert(Canon(c,false).best).second)K[n].push_back(c);};
            if(n==4){G c;c.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)c.add(i,j);emit(c);}
            for(const G& g:K[n-2]){
                auto es=g.edges();for(size_t i=0;i<es.size();i++)for(size_t j=0;j<i;j++){
                    G c=g;int x=c.subdiv(es[i]),y=c.subdiv(es[j]);c.add(x,y);emit(c);
                }
            }
            for(const G& g:K[n-4])for(auto [u,v]:g.edges()){
                G c=g;c.n+=4;c.del(u,v);int x=g.n;
                c.add(u,x);c.add(v,x+3);for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)
                    if(i!=0||j!=3)c.add(x+i,x+j);
                emit(c);
            }
            for(int i=5;i<=n-i;i+=2)for(const G& a:A[i])for(const G& b:A[n-i]){
                G c=unite(a,b);c.add(i-1,n-1);emit(c);
            }
            uint64_t mass=0;for(const G& g:K[n])mass+=fact/Canon(g,true).labs.size();
            cout<<"K "<<n<<" "<<K[n].size()<<" "<<mass<<endl;
        }else{
            for(const G& g:K[n-1])for(auto e:Canon(g,true).reps()){
                G c=g;c.subdiv(e);A[n].push_back(c);
            }
            for(const G& g:A[n-2]){
                G c=g;int p=g.n-1,x=low(g.a[p]);
                c.n+=2;c.del(p,x);c.add(x,p+1);c.add(p,p+1);
                c.add(p,p+2);c.add(p+1,p+2);A[n].push_back(c);
            }
            for(const G& g:A[n-4]){
                G c=g;int p=g.n-1,x=g.n;c.n+=4;c.add(p,x);
                for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)
                    if(i!=0||j!=3)c.add(x+i,x+j);
                A[n].push_back(c);
            }
            uint64_t mass=0,orbits=0;
            for(const G& g:A[n]){
                for(int i=0;i<n;i++)assert(pop(g.a[i])==3-(i==n-1));
                Canon aut(g,true);mass+=fact/aut.labs.size();auto reps=aut.reps();orbits+=reps.size();
                data<<n;for(int i=0;i<n;i++)data<<" "<<g.a[i];
                data<<" "<<reps.size();for(auto [u,v]:reps)data<<" "<<u*n+v;data<<"\n";
            }
            cout<<"A "<<n<<" "<<A[n].size()<<" "<<mass<<" "<<orbits<<endl;
        }
    }
    return !data.good();
}
'''
(work/"gen.cpp").write_text(src)
run(["c++","-std=c++17","-O3","gen.cpp","-o","gen"],cwd=work,check=True)
out=run([str(work/"gen")],cwd=work,check=True,capture_output=True,text=True,timeout=265)
print(out.stdout,flush=True)

# Independent count of labeled simple graphs for a prescribed degree sequence.
@cache
def all_graphs(h):
    if not any(h): return 1
    d=max(i+1 for i,c in enumerate(h) if c)
    a=list(h); a[d-1]-=1
    total=0
    for s3 in range(min(d,a[2])+1):
        for s2 in range(min(d-s3,a[1])+1):
            s1=d-s3-s2
            if s1<=a[0]:
                new=(a[0]-s1+s2,a[1]-s2+s3,a[2]-s3)
                total+=comb(a[0],s1)*comb(a[1],s2)*comb(a[2],s3)*all_graphs(new)
    return total

@cache
def connected(n,arm):
    # For arm=True a prescribed label is the unique degree-two vertex;
    # remove its component. Everything left is cubic.
    if n==0: return 0
    total=all_graphs((0,int(arm),n-int(arm)))
    return total-sum(comb(n-1,k-1)*connected(k,arm)*all_graphs((0,0,n-k))
                     for k in range(1,n))

for line in out.stdout.splitlines():
    kind,n,count,mass,*rest=line.split()
    n=int(n);arm=kind=="A"
    expected=connected(n,arm)*(n if arm else 1)
    assert int(mass)==expected,(kind,n,mass,expected)
print("All labeled masses independently verified; arm records:", (work/"arms.txt").stat().st_size,"bytes")
```
