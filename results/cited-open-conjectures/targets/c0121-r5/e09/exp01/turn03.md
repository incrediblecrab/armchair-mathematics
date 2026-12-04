```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from itertools import combinations
from collections import Counter
import subprocess, time

def edge(a,b): return (a,b) if a<b else (b,a)
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
bd={edge(i,(i+1)%8) for i in range(8)}
diag=sorted(set(combinations(range(8),2))-bd)
def image(T,k,h): return tuple(sorted(edge((k+h*a)%8,(k+h*b)%8) for a,b in T))
seeds=[T for T in combinations(diag,5) if not any(cross(e,f) for e,f in combinations(T,2))]
reps=sorted({min(image(T,k,h) for k in range(8) for h in (-1,1)) for T in seeds})
assert (len(seeds),len(reps))==(132,12)
Z=(0,)*6
E=[tuple(int(i==j) for i in range(6)) for j in range(6)]
def mul(A,B):
    C=Counter()
    for a,c in A.items():
        for b,d in B.items(): C[tuple(x+y for x,y in zip(a,b))]+=c*d
    return C
def infile(T,path):
    @lru_cache(None)
    def p(e):
        if e in T: return Counter({E[T.index(e)]:1})
        if e in bd: return Counter({E[5] if e==(0,7) else Z:1})
        f=next(f for f in T if cross(e,f))
        a,b,c,d=sorted(e+f)
        S=mul(p((a,b)),p((c,d)))+mul(p((a,d)),p((b,c)))
        i=T.index(f)
        return Counter({u[:i]+(u[i]-1,)+u[i+1:]:v for u,v in S.items()})
    for a,b,c,d in combinations(range(8),4):
        assert mul(p((a,c)),p((b,d)))==mul(p((a,b)),p((c,d)))+mul(p((a,d)),p((b,c)))
    with path.open("w") as out:
        print(*(v for e in T for v in e),file=out)
        for e in diag:
            if e not in T:
                A=p(e);print(*e,len(A),file=out)
                for u,v in A.items(): print(*u,v,file=out)

src=r'''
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
using I=long long; using W=__int128_t; using A=array<I,9>;
struct Node{int k,lo=9,hi=-1; A c{};};
struct Poly{vector<Node> a;unordered_map<int,int> idx;};
struct Term{int dx,s;I c;};
int sid,lim,T[5][2],f[15][2],w[5],ds[8],cm[15];
vector<Term> vs[15];
I cases=0,sep=0,sep3=0,rows=0,tri=0,cen=0,mid=0,res=0,mx=0;
map<vector<I>,int> pending;
I binom[17][17];
bool crosses(int a,int b,int c,int d){return (a<c&&c<b&&b<d)||(c<a&&a<d&&d<b);}
Poly product(const Poly& p,int v){
    Poly r;r.idx.reserve(p.a.size()*2+8);r.a.reserve(p.a.size()*2+8);
    for(const auto& n:p.a)for(auto t:vs[v]){
        int k=n.k+t.dx;
        auto it=r.idx.emplace(k,(int)r.a.size());
        if(it.second)r.a.push_back(Node{k});
        auto& z=r.a[it.first->second];
        z.lo=min(z.lo,n.lo+t.s);z.hi=max(z.hi,n.hi+t.s);
        assert(z.hi<=8);
        for(int i=n.lo;i<=n.hi;i++)z.c[i+t.s]+=n.c[i]*t.c;
    }
    return r;
}
void witness(int dep,int k,int j,int b){
    cout<<" seed="<<sid<<" factors=";
    for(int z=0;z<dep;z++)cout<<f[ds[z]][0]<<f[ds[z]][1]<<",";
    cout<<" center=";for(int z=0;z<5;z++)cout<<((k>>(6*z)&63)-24)<<",";
    cout<<" j="<<j<<" shear="<<b;
}
[[noreturn]] void stop(const char* type,int dep,int k,int j,int b,int t){
    cout<<"INSPECT "<<type;witness(dep,k,j,b);cout<<" t="<<t<<endl;exit(42);
}
void examine(const Node& l,const Node& c,const Node& r,int b,int dep,int j){
    int lo=min({l.lo-b,c.lo,r.lo+b}),hi=max({l.hi-b,c.hi,r.hi+b}),m=hi-lo;
    assert(m<=8);
    A L{},C{},R{};
    for(int i=l.lo;i<=l.hi;i++)L[i-b-lo]=l.c[i];
    for(int i=c.lo;i<=c.hi;i++)C[i-lo]=c.c[i];
    for(int i=r.lo;i<=r.hi;i++)R[i+b-lo]=r.c[i];
    ++tri;
    bool ok=true;
    for(int t=0;t<=2*m&&ok;t++){
        W acc=0;
        for(int i=t/2,h=t-i; i>=0&&h<=m; --i,++h){
            acc+=(W)C[i]*C[h]-(W)L[i]*R[h];
            if(i!=h)acc+=(W)C[i]*C[h]-(W)L[h]*R[i];
            if(acc<0){ok=false;break;}
        }
    }
    if(ok){++cen;return;}
    ok=true;
    for(int i=0;i<=m&&ok;i++)if(L[i])
        for(int h=0;h<=m;h++)if((W)L[i]*R[h]>(W)C[(i+h)/2]*C[(i+h+1)/2]){
            ok=false;break;
        }
    if(ok){++mid;return;}
    ++res;
    vector<I> key;
    for(const A* a:{&L,&C,&R})key.insert(key.end(),a->begin(),a->begin()+m+1);
    I g=0;for(I x:key)g=gcd(g,x);for(I& x:key)x/=g;
    if(!pending.emplace(key,1).second)return;
    for(int D=0;D<=16;D++)for(int K=0;K<=m+D;K++){
        I a=0,z=0,e=0;
        for(int i=max(0,K-D);i<=min(K,m);i++){
            a+=L[i]*binom[D][K-i];z+=C[i]*binom[D][K-i];e+=R[i]*binom[D][K-i];
        }
        if((W)z*z<(W)a*e){
            cout<<"DET";witness(dep,c.k,j,b);
            cout<<" lo,D,Krel,L,C,R="<<lo<<","<<D<<","<<K<<","<<a<<","<<z<<","<<e<<endl;exit(42);
        }
    }
}
void check(const Poly& p,int dep){
    ++cases;
    for(const auto& n:p.a){
        ++sep;
        for(int i=n.lo;i<=n.hi;i++){
            mx=max(mx,n.c[i]);
            if(!n.c[i])stop("separator gap",dep,n.k,5,0,i);
            if(i>n.lo&&i<n.hi){
                ++sep3;
                if((W)n.c[i]*n.c[i]<(W)n.c[i-1]*n.c[i+1])stop("separator det",dep,n.k,5,0,i);
            }
        }
    }
    for(int j=0;j<5;j++)if((T[j][1]-T[j][0])%2){
        int step=w[j],maxq=-1;
        for(const auto& n:p.a)maxq=max(maxq,(n.k>>(6*j))&63);
        for(const auto& n:p.a){
            if(p.idx.count(n.k-step))continue;
            const Node* line[64];int len=0,k=n.k,q=(k>>(6*j))&63;
            for(;q+len<=maxq;k+=step){
                auto it=p.idx.find(k);if(it==p.idx.end())break;
                line[len++]=&p.a[it->second];
            }
            for(int i=q+len+1;i<=maxq;i++)
                if(p.idx.count(n.k+(i-q)*step))stop("projected gap",dep,n.k,j,0,i);
            for(int b:{0,(T[j][1]%2?1:-1)}){
                ++rows;bool rising=false,falling=false;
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
        ds[dep]=v;Poly r=product(p,v);check(r,dep+1);
        if(dep+1<lim)rec(r,mask&cm[v]&~((1<<v)-1),dep+1);
    }
}
int main(int argc,char** argv){
    sid=stoi(argv[2]);lim=stoi(argv[3]);ifstream in(argv[1]);
    for(int j=0;j<5;j++){in>>T[j][0]>>T[j][1];w[j]=1<<(6*j);}
    for(int v=0;v<15;v++){
        int n;in>>f[v][0]>>f[v][1]>>n;I mass=0;
        while(n--){
            int dx=0,x,s;I c;
            for(int j=0;j<5;j++){in>>x;assert(-2<=x&&x<=2);dx+=w[j]*x;}
            in>>s>>c;assert(in&&0<=s&&s<=1&&c>0);vs[v].push_back({dx,s,c});mass+=c;
        }
        assert(mass<=32);
    }
    for(int d=0;d<=16;d++){
        binom[d][0]=binom[d][d]=1;
        for(int i=1;i<d;i++)binom[d][i]=binom[d-1][i-1]+binom[d-1][i];
    }
    for(int v=0;v<15;v++)for(int u=0;u<15;u++)
        if(!crosses(f[v][0],f[v][1],f[u][0],f[u][1]))cm[v]|=1<<u;
    int o=0;for(int x:w)o+=24*x;
    Poly p;p.a.push_back(Node{o,0,0});p.a[0].c[0]=1;p.idx.emplace(o,0);
    rec(p,(1<<15)-1,0);
    cout<<"DONE "<<sid<<" "<<lim<<" "<<cases<<" "<<sep<<" "<<sep3<<" "<<rows<<" "<<tri<<" "<<cen<<" "<<mid<<" "<<res<<" "<<pending.size()<<" "<<mx<<endl;
    if(pending.size()<=16)for(const auto& entry:pending){
        cout<<"residual";for(I x:entry.first)cout<<" "<<x;cout<<endl;
    }
}
'''
with TemporaryDirectory(prefix="glue_") as tmp:
    root=Path(tmp); (root/'scan.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3',str(root/'scan.cpp'),'-o',str(root/'scan')],check=True)
    print("DONE columns: seed degree cases sepRows sepTriples shearedRows triples centered midpoint residual unique maxCoef",flush=True)
    deadline=time.monotonic()+272
    for sid in [9,7,0,1,2,3,4,5,6,8,10,11]:
        infile(reps[sid],root/'input')
        start=time.monotonic()
        if deadline-start<2: break
        try:
            p=subprocess.run([str(root/'scan'),str(root/'input'),str(sid),'8'],capture_output=True,text=True,timeout=deadline-start)
        except subprocess.TimeoutExpired:
            print("time limit during",sid,flush=True);break
        print(p.stdout.strip(),p.stderr.strip(),"seconds",round(time.monotonic()-start,2),flush=True)
        if p.returncode: break
```
