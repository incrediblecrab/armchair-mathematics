```python
from pathlib import Path
from itertools import product
from math import gcd
from time import monotonic
import os, shutil, subprocess, tempfile

# Also check for a bundled catalogue or offline package in the task directory.
for pattern in ("**/tomlib*/PackageInfo.g", "**/gap-tomlib*.deb", "**/tomlib*.tar*"):
    for path in Path.cwd().glob(pattern):
        print("LOCAL CATALOGUE", path, flush=True)

src = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;
struct VH {
    size_t operator()(V const& v) const {
        size_t h=1;
        for(int x:v) h=(h^size_t(x+1))*1099511628211ULL;
        return h;
    }
};
struct Cl { V gen; vector<V const*> orb; };
int main(){
    string name; int d,ng,N;
    if(!(cin>>name>>d>>ng>>N)) return 1;
    assert(d<256 && N>1);
    auto start=chrono::steady_clock::now();
    string id(d,0);
    for(int i=0;i<d;i++) id[i]=i;
    vector<string> gs(ng,id), P{id};
    for(auto &s:gs) for(char &v:s){int z; cin>>z; v=z;}
    unordered_map<string,int> where{{id,0}};
    for(int i=0;i<(int)P.size();i++) for(auto &s:gs){
        string v(d,0);
        for(int j=0;j<d;j++) v[j]=P[i][(unsigned char)s[j]];
        if(where.emplace(v,P.size()).second) P.push_back(v);
        assert((int)P.size()<=N);
    }
    assert((int)P.size()==N);
    V GG;
    for(auto &s:gs) GG.push_back(where.at(s));
    V whole(N); iota(whole.begin(),whole.end(),0);
    V stab=whole,base;
    while(stab.size()>1){
        int best=-1,sz=N+1;
        for(int j=0;j<d;j++){
            int c=0;
            for(int x:stab) c+=((unsigned char)P[x][j]==j);
            if(c<sz){best=j;sz=c;}
        }
        assert(sz<(int)stab.size());
        base.push_back(best);
        V keep;
        for(int x:stab) if((unsigned char)P[x][best]==best) keep.push_back(x);
        swap(stab,keep);
    }
    unsigned long long space=1;
    for(size_t z=0;z<base.size();z++){
        assert(space<=numeric_limits<unsigned long long>::max()/d);
        space*=d;
    }
    V dense;
    unordered_map<unsigned long long,int> sparse;
    if(space<=9000000) dense.assign(space,-1);
    for(int x=0;x<N;x++){
        unsigned long long k=0;
        for(int j:base) k=k*d+(unsigned char)P[x][j];
        if(dense.empty()) assert(sparse.emplace(k,x).second);
        else {assert(dense[k]==-1);dense[k]=x;}
    }
    auto mul=[&](int a,int b){
        unsigned long long k=0;
        const auto &p=P[a], &q=P[b];
        for(int j:base) k=k*d+(unsigned char)p[(unsigned char)q[j]];
        return dense.empty()?sparse.at(k):dense[k];
    };
    V inv(N);
    for(int x=0;x<N;x++){
        string v(d,0);
        for(int j=0;j<d;j++) v[(unsigned char)P[x][j]]=j;
        inv[x]=where.at(v);
    }
    vector<V> conj(ng,V(N));
    for(int a=0;a<ng;a++) for(int x=0;x<N;x++)
        conj[a][x]=mul(mul(GG[a],x),inv[GG[a]]);
    vector<Cl> cls;
    unordered_map<V,int,VH> owner;
    auto reg=[&](V K,V gen){
        sort(K.begin(),K.end());
        int i=cls.size();
        auto ins=owner.emplace(move(K),i);
        if(!ins.second) return ins.first->second;
        cls.push_back({gen,{&ins.first->first}});
        auto &orb=cls[i].orb;
        for(size_t j=0;j<orb.size();j++) for(auto &c:conj){
            V t; t.reserve(orb[j]->size());
            for(int x:*orb[j]) t.push_back(c[x]);
            sort(t.begin(),t.end());
            auto e=owner.emplace(move(t),i);
            if(e.second) orb.push_back(&e.first->first);
            else assert(e.first->second==i);
        }
        return i;
    };
    reg({0},{}); reg(whole,GG);
    V direct,ord(N);
    for(int x=0;x<N;x++){
        V K{0};
        for(int y=x;y!=0;y=mul(y,x)) K.push_back(y);
        ord[x]=K.size();
        int i=reg(move(K),{x});
        if(i>=(int)direct.size()) direct.resize(i+1);
        direct[i]++;
    }
    int minindex=1,remaining=N;
    while(remaining>1){++minindex;remaining/=gcd(remaining,minindex);}
    const int bound=N/minindex; // A proper coset action of a simple G is faithful.
    for(int i=2;i<(int)cls.size();i++){
        const V &H=*cls[i].orb.front();
        V gens=cls[i].gen;
        int h=H.size(),k=N/h;
        bool possible=false;
        for(int m=2;m<=bound/h;m++) if(k%m==0){possible=true;break;}
        if(!possible) continue;
        V cos(N,-1),rep;
        for(int r=0;r<N;r++) if(cos[r]<0){
            int u=rep.size();
            for(int a:H) cos[mul(a,r)]=u;
            rep.push_back(r);
        }
        assert((int)rep.size()==k);
        V block(k,-1); vector<V> members;
        for(int r=0;r<k;r++) if(block[r]<0){
            int b=members.size(); members.push_back({r}); block[r]=b;
            auto &q=members.back();
            for(size_t z=0;z<q.size();z++) for(int g:gens){
                int y=cos[mul(rep[q[z]],g)];
                if(block[y]<0){block[y]=b;q.push_back(y);}
            }
        }
        int nb=members.size();
        V tried(nb),stamp(nb,-1);
        for(int b=1;b<nb;b++) if(!tried[b]){
            int x=rep[members[b][0]];
            tried[block[cos[inv[x]]]]=1;
            int multiple=lcm(h,ord[x]);
            for(int g:gens){
                multiple=lcm(multiple,ord[mul(g,x)]);
                if(multiple>bound) break;
            }
            if(multiple>bound) continue;
            V bfs{0}; stamp[0]=b;
            int size=1;
            for(size_t t=0;t<bfs.size() && size*h<=bound;t++){
                for(int u:members[bfs[t]]){
                    int w=block[cos[mul(rep[u],x)]];
                    if(stamp[w]!=b){
                        stamp[w]=b; bfs.push_back(w); size+=members[w].size();
                        if(size*h>bound) break;
                    }
                }
            }
            if(size*h<=bound){
                V K; K.reserve(size*h);
                for(int y=0;y<N;y++) if(stamp[block[cos[y]]]==b) K.push_back(y);
                assert((int)K.size()==size*h && size>1);
                V gen=gens;gen.push_back(x);reg(move(K),move(gen));
            }
        }
    }
    int n=cls.size();
    direct.resize(n);
    V ix(n);iota(ix.begin(),ix.end(),0);
    auto sz=[&](int i){return (int)cls[i].orb.front()->size();};
    stable_sort(ix.begin(),ix.end(),[&](int a,int b){return sz(a)<sz(b);});
    assert(ix.front()==0 && ix.back()==1);
    vector<V> marks(n,V(n));
    V counts(n),maximal(n,1),present(N,-1); maximal[n-1]=0;
    int tick=0;
    for(int u=0;u<n;u++){
        int i=ix[u],h=sz(i),num=cls[i].orb.size();
        assert(N%(h*num)==0);
        int mult=N/(h*num);
        for(auto K:cls[i].orb){
            ++tick;
            for(int x:*K) present[x]=tick;
            for(int v=0;v<=u;v++) if(h%sz(ix[v])==0){
                bool ok=true;
                for(int g:cls[ix[v]].gen) if(present[g]!=tick){ok=false;break;}
                if(ok) marks[u][v]+=mult;
            }
        }
        int a=N;
        for(int v=0;v<u;v++){
            a-=marks[u][v]*counts[v];
            if(u!=n-1 && marks[u][v]) maximal[v]=0;
        }
        assert(marks[u][0]==N/h && marks[u][u]==mult && a>=0 && a%mult==0);
        counts[u]=a/mult;
        assert(counts[u]==direct[i]);
        if(counts[u]){
            int phi=0;
            for(int z=1;z<=h;z++) phi+=(gcd(z,h)==1);
            assert(counts[u]==num*phi);
        }
    }
    assert(accumulate(counts.begin(),counts.end(),0)==N);
    int smallest=N,besti=-1;
    vector<pair<int,int>> rows;
    for(int u=0;u<n;u++) if(maximal[u]){
        int D=0;
        for(int v=0;v<n;v++) if(!marks[u][v]) D+=counts[v];
        rows.emplace_back(marks[u][0],D);
        if(D<smallest){smallest=D;besti=u;}
        if(325LL*D<89LL*N){
            cout<<"STRICT "<<name<<" subgroup generators (0-based): ";
            for(int g:cls[ix[u]].gen){
                cout<<"[";
                for(unsigned char c:P[g])cout<<(int)c<<",";
                cout<<"]";
            }
            cout<<" missing (cyclic order, orbit length, number of generators across orbit):";
            for(int v=0;v<n;v++) if(counts[v] && !marks[u][v])
                cout<<" ("<<sz(ix[v])<<","<<cls[ix[v]].orb.size()<<","<<counts[v]<<")";
            cout<<" D="<<D<<" N="<<N<<"\n";
        }
    }
    sort(rows.begin(),rows.end());
    cout<<"FULL "<<name<<" |G|="<<N<<" subgroup-classes="<<n<<" maximal-rows="<<rows.size();
    for(auto [deg,D]:rows){
        int a=gcd(D,N); cout<<" "<<deg<<":"<<D/a<<"/"<<N/a;
        if(name=="A5" && deg==5) assert(5*D==2*N);
    }
    cout<<"\nMIN-CERT "<<name<<" degree="<<marks[besti][0]<<" D="<<smallest
        <<" missing (order,number-of-subgroups):";
    for(int v=0;v<n;v++) if(counts[v] && !marks[besti][v])
        cout<<" ("<<sz(ix[v])<<","<<cls[ix[v]].orb.size()<<")";
    cout<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
'''

def cycle(n,*cycles):
    p=list(range(n))
    for c in cycles:
        for i,j in zip(c,c[1:]+c[:1]): p[i]=j
    return p

def field(p,e,poly):
    q=p**e
    def coeff(x):
        return [x//p**i % p for i in range(e)]
    def val(a):
        return sum((c%p)*p**i for i,c in enumerate(a))
    def add(x,y):
        return val([a+b for a,b in zip(coeff(x),coeff(y))])
    def mult(x,y):
        a,b=coeff(x),coeff(y)
        c=[0]*(2*e-1)
        for i in range(e):
            for j in range(e): c[i+j]+=a[i]*b[j]
        for k in range(len(c)-1,e-1,-1):
            for i in range(e): c[k-e+i]-=c[k]*poly[i]
        return val(c[:e])
    plus=[[add(x,y) for y in range(q)] for x in range(q)]
    times=[[mult(x,y) for y in range(q)] for x in range(q)]
    neg=[plus[x].index(0) for x in range(q)]
    return q,plus,times,neg

def projective(F,n,transforms,subset=lambda v:True):
    q,add,mul,neg=F
    inv=[0]+[mul[x].index(1) for x in range(1,q)]
    def normalize(v):
        a=inv[next(x for x in v if x)]
        return tuple(mul[a][x] for x in v)
    pts=[v for v in product(range(q),repeat=n) if any(v)
         and next(x for x in v if x)==1 and subset(v)]
    ix={v:i for i,v in enumerate(pts)}
    return [[ix[normalize(f(v))] for v in pts] for f in transforms]

def linear3(F):
    q,add,mul,_=F
    return projective(F,3,[lambda v:v[1:]+v[:1]]+
                      [lambda v,c=c:(add[v[0]][mul[c][v[1]]],v[1],v[2])
                       for c in ([1,2] if q==4 else [1])])

def unitary3():
    F=field(3,2,[1,0])
    q,add,mul,neg=F
    bar=[mul[x][mul[x][x]] for x in range(9)]
    def iso(v):
        x,y,z=v
        return add[add[mul[x][bar[z]]][mul[y][bar[y]]]][mul[z][bar[x]]]==0
    def u(a,b):
        return lambda v:(add[add[v[0]][mul[neg[bar[a]]][v[1]]]][mul[b][v[2]]],
                         add[v[1]][mul[a][v[2]]],v[2])
    return projective(F,3,[u(1,1),u(3,1),u(0,3),lambda v:(v[2],neg[v[1]],v[0])],iso)

def sp43():
    F=field(3,1,[])
    vs=[tuple(int(i==j) for j in range(4)) for i in range(4)]+[(1,0,1,0)]
    def trans(v,u):
        a=sum(v[i]*u[i+1]-v[i+1]*u[i] for i in (0,2))%3
        return tuple((v[i]+a*u[i])%3 for i in range(4))
    return projective(F,4,[lambda v,u=u:trans(v,u) for u in vs])

def psl2(p):
    return [tuple((x+1)%p for x in range(p))+(p,),
            tuple([p]+[(-pow(x,-1,p))%p for x in range(1,p)]+[0])]

jobs=[
    ("A5", [cycle(5,[0,1,2]),cycle(5,list(range(5)))],60),
    ("PSL3_3",linear3(field(3,1,[])),5616),
    ("PSU3_3",unitary3(),6048),
    ("M11",[cycle(11,list(range(11))),cycle(11,[2,6,10,7],[3,9,4,5])],7920),
    ("PSL3_4",linear3(field(2,2,[1,1])),20160),
    ("A8",[cycle(8,[0,1,2]),cycle(8,list(range(1,8)))],20160),
    ("PSp4_3",sp43(),25920)]
jobs += [(f"PSL2_{p}",psl2(p),p*(p*p-1)//2) for p in (19,23,29,31,37,41,43)]
start=monotonic()
with tempfile.TemporaryDirectory(prefix="marks-scan-") as work:
    exe=Path(work)/"scan"
    cp=subprocess.run([shutil.which("c++"),"-O3","-std=c++17","-x","c++","-","-o",str(exe)],
                      input=src,text=True,capture_output=True,timeout=45)
    if cp.returncode: raise RuntimeError(cp.stderr)
    for name,gs,N in jobs:
        left=280-(monotonic()-start)
        if left<5: break
        data=f"{name} {len(gs[0])} {len(gs)} {N}\n"+"".join(" ".join(map(str,g))+"\n" for g in gs)
        try:
            proc=subprocess.run([exe],input=data,text=True,capture_output=True,timeout=min(48,left))
            if proc.returncode:
                print("INCOMPLETE",name,"exit",proc.returncode,proc.stderr[-900:],flush=True)
            print(proc.stdout,end="",flush=True)
        except subprocess.TimeoutExpired:
            print("INCOMPLETE",name,"time limit",flush=True)
```
