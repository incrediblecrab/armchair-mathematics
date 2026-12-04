```python
from pathlib import Path
import subprocess, time

work = Path("/tmp/octagon_glue_0za9qe3c")
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using I = long long;
using W = __int128_t;
using A = array<I,9>;
struct Node { int k,lo=9,hi=-1; A c{}; };
struct Poly { vector<Node> a; unordered_map<int,int> index; };
struct Term { int dx,s; I c; };
int sid,lim,T[5][2],f[15][2],weight[5],ds[8];
vector<Term> vars[15];
int compatible[15];
string dir;
ofstream out;
I cases=0, sep=0, sep3=0, rows=0, triple=0, centered=0, midpoint=0, leftover=0, hits=0, maxcoef=0;
map<vector<I>,int> pending;
bool crosses(int a,int b,int c,int d){return (a<c&&c<b&&b<d)||(c<a&&a<d&&d<b);}
Poly multiply(const Poly& p,int v){
    Poly r;
    r.index.reserve(p.a.size()*2+8);
    r.a.reserve(p.a.size()*2+8);
    for(const Node& n:p.a) for(auto t:vars[v]){
        int k=n.k+t.dx;
        auto it=r.index.emplace(k,(int)r.a.size());
        if(it.second)r.a.push_back(Node{k});
        Node& z=r.a[it.first->second];
        z.lo=min(z.lo,n.lo+t.s);z.hi=max(z.hi,n.hi+t.s);
        assert(z.hi<=8);
        for(int i=n.lo;i<=n.hi;i++) z.c[i+t.s]+=n.c[i]*t.c;
    }
    return r;
}
void witness(ostream& o,int dep,int k,int j,int b){
    o<<sid<<" "<<dep;
    for(int z=0;z<dep;z++)o<<" "<<ds[z];
    for(int z=0;z<5;z++)o<<" "<<((k>>(6*z)&63)-24);
    o<<" "<<j<<" "<<b;
}
[[noreturn]] void stop(const char* type,int dep,int k,int j,int b,int t){
    cout<<"INSPECT "<<type<<" ";witness(cout,dep,k,j,b);cout<<" "<<t<<endl;exit(42);
}
void examine(const Node& l,const Node& c,const Node& r,int b,int dep,int j){
    // Use s+b*(q-q_center); the omitted translation is common to the triple.
    int lo=min({l.lo-b,c.lo,r.lo+b}),hi=max({l.hi-b,c.hi,r.hi+b}),m=hi-lo;
    assert(m<=8);
    A L{},C{},R{};
    for(int i=l.lo;i<=l.hi;i++) L[i-b-lo]=l.c[i];
    for(int i=c.lo;i<=c.hi;i++) C[i-lo]=c.c[i];
    for(int i=r.lo;i<=r.hi;i++) R[i+b-lo]=r.c[i];
    ++triple;
    bool ok=true;
    for(int t=0;t<=2*m&&ok;t++){
        W acc=0;
        for(int i=t/2,h=t-i; i>=0&&h<=m; --i,++h){
            acc+=(W)C[i]*C[h]-(W)L[i]*R[h];
            if(i!=h)acc+=(W)C[i]*C[h]-(W)L[h]*R[i];
            if(acc<0){ok=false;break;}
        }
    }
    if(ok){++centered;return;}
    ok=true;
    for(int i=0;i<=m&&ok;i++) if(L[i])
        for(int h=0;h<=m;h++) if((W)L[i]*R[h]>(W)C[(i+h)/2]*C[(i+h+1)/2]){
            ok=false;break;
        }
    if(ok){++midpoint;return;}
    ++leftover;
    vector<I> key;
    for(const A* a:{&L,&C,&R})key.insert(key.end(),a->begin(),a->begin()+m+1);
    I g=0;for(I x:key)g=gcd(g,x);for(I& x:key)x/=g;
    if(!pending.emplace(key,1).second){++hits;return;}
    out<<m;
    for(I x:key)out<<" "<<x;
    out<<" | ";witness(out,dep,c.k,j,b);out<<" "<<lo<<" "<<g<<"\n";
    for(int D=0;D<=12;D++){
        I bin[13]={1};
        for(int i=1;i<=D;i++)bin[i]=bin[i-1]*(D-i+1)/i;
        for(int K=0;K<=m+D;K++){
            I a=0,z=0,e=0;
            for(int i=max(0,K-D);i<=min(K,m);i++){
                a+=L[i]*bin[K-i];z+=C[i]*bin[K-i];e+=R[i]*bin[K-i];
            }
            if((W)z*z<(W)a*e){
                out.flush();
                cout<<"DET ";witness(cout,dep,c.k,j,b);
                cout<<" lo,D,Krel,L,C,R "<<lo<<" "<<D<<" "<<K<<" "<<a<<" "<<z<<" "<<e<<endl;exit(42);
            }
        }
    }
}
void check(const Poly& p,int dep){
    ++cases;
    for(const auto& n:p.a){
        ++sep;
        for(int i=n.lo;i<=n.hi;i++){
            maxcoef=max(maxcoef,n.c[i]);
            if(!n.c[i])stop("separator gap",dep,n.k,5,0,i);
            if(i>n.lo&&i<n.hi){
                ++sep3;
                if((W)n.c[i]*n.c[i]<(W)n.c[i-1]*n.c[i+1])stop("separator det",dep,n.k,5,0,i);
            }
        }
    }
    for(int j=0;j<5;j++)if((T[j][1]-T[j][0])%2){
        int w=weight[j],maxq=-1;
        for(const auto& n:p.a) maxq=max(maxq,(n.k>>(6*j))&63);
        for(const auto& n:p.a){
            if(p.index.count(n.k-w))continue;
            const Node* line[64];int len=0,k=n.k;
            for(;;k+=w){
                auto it=p.index.find(k);if(it==p.index.end())break;
                line[len++]=&p.a[it->second];
            }
            for(int i=((k>>(6*j))&63)+1;i<=maxq;i++)
                if(p.index.count(k+(i-((k>>(6*j))&63))*w))stop("projected gap",dep,n.k,j,0,i);
            for(int b:{0,(T[j][1]%2?1:-1)}){
                ++rows;
                bool rising=false,falling=false;
                for(int i=1;i<len;i++){
                    int dl=line[i]->lo-line[i-1]->lo+b,dh=line[i]->hi-line[i-1]->hi+b;
                    if((rising&&dl<0)||(falling&&dh>0))stop("strip support",dep,n.k,j,b,i);
                    rising|=dl>0;falling|=dh<0;
                }
                for(int i=1;i+1<len;i++)examine(*line[i-1],*line[i],*line[i+1],b,dep,j);
            }
        }
    }
}
void rec(const Poly& p,int mask,int dep){
    for(int v=0;v<15;v++)if(mask&(1<<v)){
        ds[dep]=v;
        Poly r=multiply(p,v);check(r,dep+1);
        if(dep+1<lim)rec(r,mask&compatible[v]&~((1<<v)-1),dep+1);
    }
}
int main(int argc,char** argv){
    dir=argv[1];sid=stoi(argv[2]);lim=stoi(argv[3]);
    ifstream in(dir+"/seed"+to_string(sid)+".txt");
    out.open(dir+"/pending_"+to_string(sid)+"_"+to_string(lim)+".txt");
    for(int j=0;j<5;j++){in>>T[j][0]>>T[j][1];weight[j]=1<<(6*j);}
    int nv;in>>nv;assert(nv==15);
    I maxmass=0;
    for(int v=0;v<nv;v++){
        int n;in>>f[v][0]>>f[v][1]>>n;I mass=0;
        while(n--){
            int dx=0,x,s;I c;
            for(int j=0;j<5;j++){in>>x;assert(-2<=x&&x<=2);dx+=weight[j]*x;}
            in>>s>>c;assert(0<=s&&s<=1&&c>0);vars[v].push_back({dx,s,c});mass+=c;
        }
        maxmass=max(maxmass,mass);
    }
    assert(maxmass<=32); // Every input coefficient is bounded by 32^8; even 2^12 binomial extraction fits int64.
    for(int v=0;v<nv;v++)for(int u=0;u<nv;u++)
        if(!crosses(f[v][0],f[v][1],f[u][0],f[u][1]))compatible[v]|=1<<u;
    int origin=0;for(int w:weight)origin+=24*w;
    Poly p;p.a.push_back(Node{origin,0,0});p.a[0].c[0]=1;p.index.emplace(origin,0);
    rec(p,(1<<15)-1,0);
    cout<<"sid,degree,cases,separatorRows,separatorTriples,shearedRows,triples,centered,midpoint,residual,uniqueResidual,maxCoef "
        <<sid<<" "<<lim<<" "<<cases<<" "<<sep<<" "<<sep3<<" "<<rows<<" "<<triple<<" "<<centered<<" "<<midpoint<<" "<<leftover<<" "<<pending.size()<<" "<<maxcoef<<endl;
}
'''
(work/"glue.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-o",str(work/"glue"),str(work/"glue.cpp")],check=True)
for sid,degree in [(i,5) for i in range(12)]+[(9,8)]:
    start=time.monotonic()
    p=subprocess.run([str(work/"glue"),str(work),str(sid),str(degree)],capture_output=True,text=True,timeout=140)
    print(p.stdout.strip(),p.stderr.strip(),"seconds",round(time.monotonic()-start,2),flush=True)
    if p.returncode: break
```
