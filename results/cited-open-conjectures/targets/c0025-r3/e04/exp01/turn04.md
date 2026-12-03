```python
from itertools import combinations, product
from pathlib import Path
from math import gcd
from fractions import Fraction
from time import monotonic
import re, shutil, subprocess, tempfile

# Fill the gaps among nonabelian simple groups of order < 100000 without
# assuming that a list of maximal subgroups, or their embeddings, is known.
src = r'''
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;
using U=unsigned long long;
struct Hash {
    size_t operator()(const V& v) const {
        U h=1469598103934665603ULL;
        for(int x:v) h=(h^x)*1099511628211ULL;
        return h;
    }
};
struct Cl {V gen; vector<const V*> orb;};
int main(){
    string name; int d,s,N;
    cin>>name>>d>>s>>N; assert(d<256);
    string id(d,0);
    for(int j=0;j<d;j++) id[j]=j;
    vector<string> gs(s,id),el{id};
    for(auto &g:gs) for(char &c:g){int v;cin>>v;c=v;}
    unordered_map<string,int> ix{{id,0}};
    for(int x=0;x<(int)el.size();x++) for(auto &g:gs){
        string z(d,0);
        for(int j=0;j<d;j++) z[j]=el[x][(unsigned char)g[j]];
        if(ix.emplace(z,el.size()).second) el.push_back(z);
        assert((int)el.size()<=N);
    }
    assert((int)el.size()==N);
    V all(N);iota(all.begin(),all.end(),0);
    V stab=all,base,gens;
    for(auto &g:gs) gens.push_back(ix.at(g));
    U space=1;
    while(stab.size()>1){
        int pt=-1,best=stab.size();
        for(int j=0;j<d;j++){
            int n=0;
            for(int x:stab) n+=((unsigned char)el[x][j]==j);
            if(n<best){best=n;pt=j;}
        }
        assert(pt>=0);
        base.push_back(pt);space*=d;
        stab.erase(remove_if(stab.begin(),stab.end(),
                     [&](int x){return (unsigned char)el[x][pt]!=pt;}),stab.end());
    }
    V dense;
    unordered_map<U,int> sparse;
    if(space<=8000000) dense.assign(space,-1);
    for(int x:all){
        U k=0;
        for(int j:base) k=k*d+(unsigned char)el[x][j];
        if(dense.empty()) assert(sparse.emplace(k,x).second);
        else {assert(dense[k]==-1);dense[k]=x;}
    }
    auto mul=[&](int a,int b){
        U k=0;
        for(int j:base) k=k*d+(unsigned char)el[a][(unsigned char)el[b][j]];
        return dense.empty()?sparse.at(k):dense[k];
    };
    V inv(N);
    for(int x:all){
        string z(d,0);
        for(int j=0;j<d;j++) z[(unsigned char)el[x][j]]=j;
        inv[x]=ix.at(z);
    }
    ix.clear();ix.rehash(0);
    vector<V> conj(s,V(N));
    for(int j=0;j<s;j++) for(int x:all)
        conj[j][x]=mul(mul(gens[j],x),inv[gens[j]]);
    unordered_map<V,int,Hash> owner;
    vector<Cl> cl;
    auto reg=[&](V K,V gen){
        sort(K.begin(),K.end());
        int i=cl.size();
        auto a=owner.emplace(move(K),i);
        if(!a.second) return a.first->second;
        cl.push_back({gen,{&a.first->first}});
        auto &o=cl.back().orb;
        for(size_t t=0;t<o.size();t++) for(auto &c:conj){
            V L; L.reserve(o[t]->size());
            for(int x:*o[t]) L.push_back(c[x]);
            sort(L.begin(),L.end());
            auto b=owner.emplace(move(L),i);
            if(b.second) o.push_back(&b.first->first);
            else assert(b.first->second==i);
        }
        return i;
    };
    reg({0},{});reg(all,gens);
    V direct,ord(N);
    for(int x:all){
        V K{0};
        for(int z=x;z;z=mul(z,x)) K.push_back(z);
        ord[x]=K.size();
        int i=reg(move(K),{x});
        if(i>=(int)direct.size()) direct.resize(i+1);
        direct[i]++;
    }
    int lb=1,rem=N;
    while(rem>1){++lb;rem/=gcd(rem,lb);}
    int bound=N/lb; // A proper subgroup has index k with N dividing k!.
    for(int i=2;i<(int)cl.size();i++){
        const V &H=*cl[i].orb[0];
        V hg=cl[i].gen;
        int h=H.size(),k=N/h;
        bool possible=false;
        for(int z=2;z<=bound/h;z++) if(k%z==0){possible=true;break;}
        if(!possible) continue;
        V cos(N,-1),rep;
        for(int r:all) if(cos[r]<0){
            for(int a:H) cos[mul(a,r)]=rep.size();
            rep.push_back(r);
        }
        assert((int)rep.size()==k);
        V block(k,-1);vector<V> parts;
        for(int r=0;r<k;r++) if(block[r]<0){
            int b=parts.size();parts.push_back({r});block[r]=b;
            auto &q=parts.back();
            for(size_t j=0;j<q.size();j++) for(int g:hg){
                int y=cos[mul(rep[q[j]],g)];
                if(block[y]<0){block[y]=b;q.push_back(y);}
            }
        }
        int nb=parts.size();
        V skip(nb),stamp(nb,-1);
        for(int b=1;b<nb;b++) if(!skip[b]){
            int x=rep[parts[b][0]];
            skip[block[cos[inv[x]]]]=1;
            int m=lcm(h,ord[x]);
            for(int g:hg){
                m=lcm(m,ord[mul(g,x)]);
                if(m>bound) break;
            }
            if(m>bound) continue;
            V bfs{0};stamp[0]=b;
            int reached=1;
            for(size_t j=0;j<bfs.size() && reached*h<=bound;j++){
                for(int u:parts[bfs[j]]){
                    int w=block[cos[mul(rep[u],x)]];
                    if(stamp[w]!=b){
                        stamp[w]=b;bfs.push_back(w);reached+=parts[w].size();
                        if(reached*h>bound) break;
                    }
                }
            }
            if(reached*h<=bound){
                V K; K.reserve(reached*h);
                for(int w:bfs) for(int u:parts[w]) for(int g:H)
                    K.push_back(mul(g,rep[u]));
                assert((int)K.size()==reached*h && reached>1);
                V gg=hg;gg.push_back(x);reg(move(K),move(gg));
            }
        }
    }
    int n=cl.size();direct.resize(n);
    auto sz=[&](int i){return (int)cl[i].orb[0]->size();};
    V o(n);iota(o.begin(),o.end(),0);
    stable_sort(o.begin(),o.end(),[&](int a,int b){return sz(a)<sz(b);});
    assert(o[0]==0 && o.back()==1);
    V mass(n),mx(n,1),has(N,-1);mx.back()=0;
    vector<V> support(n);
    int tick=0;
    for(int u=0;u<n;u++){
        int i=o[u],h=sz(i),num=cl[i].orb.size();
        assert(N%(h*num)==0);
        int mult=N/(h*num);
        V row(u+1);
        for(auto K:cl[i].orb){
            ++tick;for(int x:*K) has[x]=tick;
            for(int v=0;v<=u;v++) if(h%sz(o[v])==0){
                bool ok=true;
                for(int y:cl[o[v]].gen) if(has[y]!=tick){ok=false;break;}
                if(ok) row[v]+=mult;
            }
        }
        int a=N;
        for(int v=0;v<=u;v++) if(row[v]){
            support[u].push_back(v);
            if(v<u){a-=row[v]*mass[v];if(u<n-1) mx[v]=0;}
        }
        assert(row[0]==N/h && row[u]==mult && a>=0 && a%mult==0);
        mass[u]=a/mult;
        assert(mass[u]==direct[i]);
        if(mass[u]){
            int phi=0;for(int z=1;z<=h;z++) phi+=(gcd(z,h)==1);
            assert(mass[u]==num*phi);
        }
    }
    assert(accumulate(mass.begin(),mass.end(),0)==N);
    vector<pair<int,int>> rows;
    int least=N,imin=-1;
    for(int u=0;u<n;u++) if(mx[u]){
        int D=N;for(int v:support[u]) D-=mass[v];
        rows.emplace_back(N/sz(o[u]),D);
        if(D<least){least=D;imin=u;}
        if(325LL*D<89LL*N){
            cout<<"STRICT "<<name<<" D="<<D<<" N="<<N<<" subgroup gens (zero-based):";
            for(int g:cl[o[u]].gen){
                cout<<" [";for(unsigned char j:el[g]) cout<<(int)j<<",";cout<<"]";
            }
            cout<<" missing (cyclic order,normalizer index):";
            for(int v=0;v<n;v++) if(mass[v] &&
                    !binary_search(support[u].begin(),support[u].end(),v))
                cout<<" ("<<sz(o[v])<<","<<cl[o[v]].orb.size()<<")";
            cout<<"\n";
        }
    }
    sort(rows.begin(),rows.end());
    cout<<"FULL "<<name<<" "<<N<<" "<<n<<" "<<rows.size()<<" "<<least<<" rows";
    for(auto [k,D]:rows){int f=gcd(N,D);cout<<" "<<k<<":"<<D/f<<"/"<<N/f;}
    cout<<"\nMIN-CERT degree "<<N/sz(o[imin])<<" missing (cyclic order,normalizer index)";
    for(int v=0;v<n;v++) if(mass[v] &&
            !binary_search(support[imin].begin(),support[imin].end(),v))
        cout<<" ("<<sz(o[v])<<","<<cl[o[v]].orb.size()<<")";
    cout<<endl;
}
'''

class Field:
    def __init__(self,p,e,poly):
        self.p,self.e,self.q=p,e,p**e
        q=self.q
        digs=[[x//(p**i)%p for i in range(e)] for x in range(q)]
        def val(c):
            return sum((c[i]%p)*p**i for i in range(e))
        def times(a,b):
            c=[0]*(2*e-1)
            for i,j in product(range(e),repeat=2):
                c[i+j]+=a[i]*b[j]
            for k in range(len(c)-1,e-1,-1):
                for i in range(e):
                    c[k-e+i]-=c[k]*poly[i]
            return val(c)
        self.A=[[val([x+y for x,y in zip(a,b)]) for b in digs] for a in digs]
        self.M=[[times(a,b) for b in digs] for a in digs]
        self.neg=[row.index(0) for row in self.A]
        self.inv=[0]+[row.index(1) for row in self.M[1:]]
    def power(self,a,t):
        b=1
        for _ in range(t):
            b=self.M[b][a]
        return b
    def primitive(self):
        return next(a for a in range(1,self.q)
                    if len({self.power(a,i) for i in range(self.q-1)})==self.q-1)
    def normalize(self,v):
        b=self.inv[next(a for a in v if a)]
        return tuple(self.M[b][x] for x in v)

def project(F,pts,fs):
    ix={v:i for i,v in enumerate(pts)}
    return [[ix[F.normalize(f(v))] for v in pts] for f in fs]

def psl2(F):
    q=F.q
    gs=[[F.A[x][F.p**j] for x in range(q)]+[q] for j in range(F.e)]
    gs.append([q]+[F.neg[F.inv[x]] for x in range(1,q)]+[0])
    return f"PSL2_{q}",gs,q*(q*q-1)//gcd(2,q-1)

def suzuki8():
    F=Field(2,3,[1,1,0])
    A,M,P=F.A,F.M,F.power
    pts=[(1,a,b,A[A[P(a,6)][M[a][b]]][P(b,4)]) for a,b in product(range(8),repeat=2)]
    pts.append((0,0,0,1))
    c=F.primitive()
    def u1(v):
        x,y,z,t=v
        return x,A[x][y],A[A[x][y]][z],A[A[x][z]][t]
    def u2(v):
        x,y,z,t=v
        return x,y,A[x][z],A[A[x][y]][t]
    return "Sz8",project(F,pts,[u1,u2,lambda v:v[::-1],
        lambda v:tuple(M[t][x] for x,t in zip(v,(1,c,P(c,5),P(c,6))))]),29120

def psu3(q,F):
    A,M,ng,iv=F.A,F.M,F.neg,F.inv
    bar=[F.power(x,q) for x in range(q*q)]
    def trace(x):
        return A[x][bar[x]]
    pts=[(1,a,b) for a,b in product(range(q*q),repeat=2) if A[trace(b)][M[a][bar[a]]]==0]
    pts.append((0,0,1))
    assert len(pts)==q**3+1
    b=next(i for i in range(q*q) if trace(i)==ng[1])
    z=next(i for i in range(1,q*q) if not trace(i))
    c=F.primitive()
    fs=[lambda v:(A[A[v[0]][ng[v[1]]]][M[b][v[2]]],A[v[1]][v[2]],v[2]),
        lambda v:(A[v[0]][M[z][v[2]]],v[1],v[2]),
        lambda v:(v[2],ng[v[1]],v[0]),
        lambda v:(M[c][v[0]],M[M[bar[c]][iv[c]]][v[1]],M[iv[bar[c]]][v[2]])]
    return f"PSU3_{q}",project(F,pts,fs),q**3*(q**3+1)*(q*q-1)//gcd(3,q+1)

def cyc(n,*cs):
    s=list(range(n))
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]): s[i]=j
    return s

def m12():
    a,b=cyc(12,list(range(11))),cyc(12,[2,6,10,7],[3,9,4,5])
    subsets=set(combinations(range(11),5))
    while subsets:
        seed=subsets.pop();q=[seed]
        for x in q:
            for g in (a,b):
                y=tuple(sorted(g[j] for j in x))
                if y in subsets:
                    subsets.remove(y);q.append(y)
        if len(q)==66: break
    assert len(q)==66 and len({c for x in q for c in combinations(x,4)})==330
    blocks={frozenset(x+(11,)) for x in q}
    pts=frozenset(range(12))
    blocks|={pts-B for B in blocks}
    def match(r,cs):
        if not r:
            yield cyc(12,*cs)
        else:
            for j in r[1:]:
                yield from match(tuple(i for i in r[1:] if i!=j),cs+[[r[0],j]])
    c=next(g for g in match(tuple(range(12)),[])
           if all(frozenset(g[i] for i in B) in blocks for B in blocks))
    return "M12",[a,b,c],95040

def psl35():
    F=Field(5,1,[])
    pts=[v for v in product(range(5),repeat=3) if any(v) and F.normalize(v)==v]
    return "PSL3_5",project(F,pts,[lambda v:v[1:]+v[:1],
        lambda v:((v[0]+v[1])%5,v[1],v[2])]),372000

jobs=[psl2(Field(5,2,[2,0])),psl2(Field(3,3,[1,2,0])),
      psl2(Field(2,5,[1,0,1,0,0])),psl2(Field(7,2,[1,0])),
      psl2(Field(47,1,[])),psl2(Field(53,1,[])),
      suzuki8(),psu3(4,Field(2,4,[1,1,0,0])),m12(),
      ("A9",[cyc(9,[0,1,2]),cyc(9,list(range(9)))],181440),
      psu3(5,Field(5,2,[2,0])),psl35()]
done=[]
start=monotonic()
with tempfile.TemporaryDirectory(prefix="simple-marks-") as work:
    exe=Path(work)/"scan"
    cp=subprocess.run([shutil.which("c++"),"-O3","-std=c++17","-x","c++","-","-o",str(exe)],
                      input=src,text=True,capture_output=True,timeout=40)
    if cp.returncode: raise RuntimeError(cp.stderr)
    for name,gs,N in jobs:
        left=280-(monotonic()-start)
        if left<5: break
        assert all(sorted(g)==list(range(len(gs[0]))) for g in gs)
        inp=f"{name} {len(gs[0])} {len(gs)} {N}\n"+"".join(" ".join(map(str,g))+"\n" for g in gs)
        try:
            p=subprocess.run([exe],input=inp,text=True,capture_output=True,timeout=min(65,left))
        except subprocess.TimeoutExpired:
            print("INCOMPLETE",name,"timeout",flush=True)
            continue
        print(p.stdout,end="",flush=True)
        if p.returncode:
            print("INCOMPLETE",name,"exit",p.returncode,p.stderr[-800:],flush=True)
            continue
        m=re.search(r"^FULL \S+ (\d+) (\d+) (\d+) (\d+) rows",p.stdout,re.M)
        order,n,k,D=map(int,m.groups())
        assert order==N
        done.append((name,n,k,Fraction(D,N)))
print("ADDITIONAL",len(done),"tables",sum(x[1] for x in done),"classes",
      sum(x[2] for x in done),"maximal rows")
print("CUMULATIVE distinct reconstructions",22+len(done),"tables",
      816+sum(x[1] for x in done),"classes",106+sum(x[2] for x in done),"maximal rows",
      "minimum",min([Fraction(2,7)]+[x[3] for x in done]))
print("Unfinished additional groups:",sorted({j[0] for j in jobs}-{x[0] for x in done}))
```
