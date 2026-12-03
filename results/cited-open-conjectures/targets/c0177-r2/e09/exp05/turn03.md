```python
import tempfile, subprocess, time
from pathlib import Path
from itertools import permutations, product
from collections import Counter

w=Path(tempfile.mkdtemp(prefix="projected_"))
def cyc(a): return list(zip(a,a[1:]+a[:1]))
rows=['02413','03124','02314','01234','01234','01234']
pent=[cyc([5*i+int(k) for k in row]) for i,row in enumerate(rows)]
mult={(0,4):2,(1,3):2,(1,5):2,(2,4):2,(0,5):3,(2,3):3,(1,4):1}
nb=[[] for i in rows]
for (i,j),m in mult.items():
    nb[i]+=[(j,k) for k in range(m)];nb[j]+=[(i,k) for k in range(m)]
L={(i,j,k):(5*i+sorted(nb[i]).index((j,k)),5*j+sorted(nb[j]).index((i,k))) for (i,j),m in mult.items() for k in range(m)}
cap=cyc([0,3,9,2,1,8])+cyc([4,7,12])+cyc([5,6,13])+[(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)]
def make(th,p,q):
    if th:
        E=sum(pent[1:5],[])
        for k,i in enumerate((0,5)):
            u,v,x,y,z=range(5*i,5*i+5);s,t=30+2*k,31+2*k
            E += [(s,u),(u,t),(s,v),(v,x),(x,t),(s,y),(y,z),(z,t)]
        f=lambda a:p[a] if a<5 else 25+q[a-25] if a>=25 else a
        E += [(f(a),f(b)) for a,b in L.values()]
    else:
        E=sum(pent,[]); cut=set()
        for (i,j),h,(keep,perm) in zip([(0,5),(2,3)],[30,44],[p,q]):
            E += [(a+h,b+h) for a,b in cap]
            ends=[]
            for k in range(3):
                if k!=keep:cut.add((i,j,k));ends.extend(L[i,j,k])
            E += list(zip(ends,[a+h for a in perm]))
        E += [e for k,e in L.items() if k not in cut]
    n=34 if th else 58
    g=[[] for i in range(n)]
    for a,b in E:
        assert a!=b and b not in g[a]
        g[a].append(b);g[b].append(a)
    assert all(len(z)==3 for z in g)
    D=[]
    for i in range(n):
        d=[-1]*n;d[i]=0;Q=[i]
        for a in Q:
            for b in g[a]:
                if d[b]<0:d[b]=d[a]+1;Q.append(b)
        assert len(Q)==n
        D.append(d)
    return g,D
def canon(g,D,th):
    n=len(g); mark=[int(5<=v<25 if th else v<30) for v in range(n)]
    def ranks(keys):
        d={k:i for i,k in enumerate(sorted(set(keys)))}
        return [d[k] for k in keys]
    def rec(c):
        while True:
            d=ranks([(c[i],tuple(sorted(c[j] for j in g[i]))) for i in range(n)])
            if d==c:break
            c=d
        cells=[[] for _ in range(max(c)+1)]
        for i,k in enumerate(c): cells[k].append(i)
        if len(cells)==n:
            return bytes(z for (i,) in cells for z in (mark[i],*sorted(c[j] for j in g[i])))
        _,_,cell=min((len(s),k,s) for k,s in enumerate(cells) if len(s)>1)
        vals=[]
        for i in cell:
            d=c.copy();d[i]=len(cells);vals.append(rec(d))
        return min(vals)
    return rec(ranks([(mark[i],tuple(sorted(d))) for i,d in enumerate(D)]))
cpp=r'''
#include <array>
#include <vector>
#include <map>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
using namespace std;
using U=uint64_t; using A=array<U,4>; using Bits=vector<U>;
struct Pat{A c{},f{};}; using VP=vector<Pat>;
int n;unsigned char D[64][64];U nb[64][4];int rad[]={1,1,2,3};
bool ok(const Pat &a,const Pat &b){
    return !((a.f[0]&b.c[0])|(a.f[1]&b.c[1])|(a.f[2]&b.c[2])|(a.f[3]&b.c[3]));
}
Pat join(Pat a,const Pat&b){for(int k=0;k<4;k++){a.c[k]|=b.c[k];a.f[k]|=b.f[k];}return a;}
VP pats(vector<int>a){
    for(unsigned i=1;i<a.size();i++){
        auto score=[&](int v){int s=0;for(unsigned j=0;j<i;j++)s+=max(0,4-int(D[v][a[j]]));return s;};
        auto it=max_element(a.begin()+i,a.end(),[&](int x,int y){return score(x)<score(y);});swap(*it,a[i]);
    }
    VP v(1);
    for(int i:a){
        VP t;
        for(auto &p:v)for(int k=0;k<4;k++)if(!(p.f[k]>>i&1)){
            Pat z=p;z.c[k]|=U(1)<<i;z.f[k]|=nb[i][k];t.push_back(z);
        }
        v.swap(t);
    }
    return v;
}
vector<int> seq(int x,int y){vector<int> v;for(int i=x;i<y;i++)v.push_back(i);return v;}
vector<int> cat(vector<int>a,vector<int>b){a.insert(a.end(),b.begin(),b.end());return a;}
VP pairs(const VP&a,const VP&b){VP v;for(auto&x:a)for(auto&y:b)if(ok(x,y))v.push_back(join(x,y));return v;}
struct Table{
    U supp=0;Bits all,occ[64][4];map<A,Bits> cache;
    Table(const VP&v):all((v.size()+63)/64,~U(0)){
        if(v.size()%64)all.back()=(U(1)<<(v.size()%64))-1;
        if(!v.empty())for(auto x:v[0].c)supp|=x;
        for(int i=0;i<n;i++)if(supp>>i&1)for(int k=0;k<4;k++)occ[i][k]=Bits(all.size());
        for(unsigned j=0;j<v.size();j++)for(int k=0;k<4;k++)for(U s=v[j].c[k];s;s&=s-1)
            occ[__builtin_ctzll(s)][k][j/64]|=U(1)<<(j%64);
    }
    const Bits* match(const Pat&p){
        A key=p.f;for(U &x:key)x&=supp;
        auto it=cache.try_emplace(key);
        if(it.second){
            Bits &b=it.first->second;b=all;
            for(int k=0;k<4;k++)for(U x=key[k];x;x&=x-1){
                auto &z=occ[__builtin_ctzll(x)][k];for(unsigned j=0;j<b.size();j++)b[j]&=~z[j];
            }
        }
        return &it.first->second;
    }
};
bool intersects(const Bits&a,const Bits&b){for(unsigned j=0;j<a.size();j++)if(a[j]&b[j])return true;return false;}
int mask(U v,const vector<int>&port){int m=0;for(unsigned j=0;j<port.size();j++)if(v>>port[j]&1)m|=1<<j;return m;}
using Hist=array<int,16>;
vector<Hist> side(const VP&mid,const VP&core,const VP&hidden,const vector<int>&port){
    Table h(hidden);vector<const Bits*> mh;
    for(auto &m:mid)mh.push_back(h.match(m));
    vector<Hist> out(mid.size(),Hist{});
    for(int bm=0;bm<(1<<port.size());bm++){
        VP rows;vector<const Bits*> ch;
        for(auto &p:core)if(mask(p.c[3],port)==bm){rows.push_back(p);ch.push_back(h.match(p));}
        if(rows.empty())continue;
        Table t(rows);map<const Bits*,Bits> feas;
        for(unsigned i=0;i<mid.size();i++){
            auto it=feas.try_emplace(mh[i]);
            Bits &b=it.first->second;
            if(it.second){
                b=Bits(t.all.size());
                for(unsigned j=0;j<ch.size();j++)if(intersects(*mh[i],*ch[j]))b[j/64]|=U(1)<<(j%64);
            }
            const Bits &a=*t.match(mid[i]);int count=0;
            for(unsigned j=0;j<a.size();j++)count+=__builtin_popcountll(a[j]&b[j]);
            out[i][bm]=count;
        }
    }
    return out;
}
U countproj(bool th){
    auto pen=[](int i){return pats(seq(5*i,5*i+5));};
    VP mid=pairs(pen(1),pen(4)), rc=pairs(pen(2),pen(3));
    auto left=cat(seq(0,5),seq(25,th?34:44)),right=seq(10,20);
    if(!th)right=cat(right,seq(44,58));
    vector<int>lp,rp;
    for(int a:left)for(int b:right){
        assert(D[a][b]>=3);
        if(D[a][b]==3){
            assert(th || a<30);assert(b<30);
            if(find(lp.begin(),lp.end(),a)==lp.end())lp.push_back(a);
            if(find(rp.begin(),rp.end(),b)==rp.end())rp.push_back(b);
        }
    }
    assert(lp.size()<=4 && rp.size()<=4);
    int nl=1<<lp.size(),nr=1<<rp.size();int ban[16]={};
    for(int r=0;r<nr;r++)for(unsigned i=0;i<lp.size();i++)for(unsigned j=0;j<rp.size();j++)
        if((r>>j&1) && D[lp[i]][rp[j]]==3)ban[r]|=1<<i;
    auto R=side(mid,rc,th?VP(1):pats(seq(44,58)),rp);
    vector<Hist>L;
    if(th){
        VP h=pats(left);L.resize(mid.size(),Hist{});
        for(int m=0;m<nl;m++){
            VP rows;for(auto &p:h)if(mask(p.c[3],lp)==m)rows.push_back(p);
            if(rows.empty())continue;
            Table t(rows);
            for(unsigned j=0;j<mid.size();j++){
                const Bits &b=*t.match(mid[j]);
                L[j][m]=any_of(b.begin(),b.end(),[](U x){return x!=0;});
            }
        }
    }else L=side(mid,pairs(pen(0),pen(5)),pats(seq(30,44)),lp);
    U total=0;
    for(unsigned j=0;j<mid.size();j++)for(int r=0;r<nr;r++)if(R[j][r]){
        int num=0;for(int l=0;l<nl;l++)if(!(l&ban[r]))num+=L[j][l];
        total+=U(R[j][r])*(th?(num!=0):num);
    }
    return total;
}
int main(int argc,char**argv){
    bool th=string(argv[1])=="theta";n=th?34:58;
    ifstream in(argv[2],ios::binary);
    for(int i=0;in.peek()!=EOF;i++){
        for(int j=0;j<n;j++){in.read((char*)D[j],n);assert(in);}
        for(int j=0;j<n;j++)for(int k=0;k<4;k++){
            nb[j][k]=0;for(int l=0;l<n;l++)if(D[j][l]<=rad[k])nb[j][k]|=U(1)<<l;
        }
        cout<<i<<" "<<countproj(th)<<endl;
    }
}
'''
(w/'c.cpp').write_text(cpp)
subprocess.run(['g++','-std=c++17','-O3','-march=native',str(w/'c.cpp'),'-o',str(w/'c')],check=True)
au=[(0,1,2,3,4),(0,3,4,1,2),(0,2,1,4,3),(0,4,3,2,1)]
T=[p for p in permutations(range(5)) if p==min(tuple(a[i] for i in p) for a in au)]
# The automorphisms of the cap 6-cycle preserving {0,2} act regularly on its four ports.
C=list(product(range(3),[(1,)+p for p in permutations((3,8,9))]))
for name,opts,limit in [('theta',T,120),('cap',C,130)]:
    th=name=='theta';reps={};weights=Counter();params=[]
    with open(w/'data','wb') as f:
        for p,q in product(opts,repeat=2):
            g,D=make(th,p,q);key=canon(g,D,th)
            if key not in reps:
                reps[key]=len(params);params.append((p,q));f.write(bytes(x for row in D for x in row))
            weights[reps[key]]+=16
    print(name,'marked orbits',len(params),'weight distribution',sorted(Counter(weights.values()).items()),flush=True)
    t=time.monotonic()
    with open(w/'out','w') as f:
        proc=subprocess.Popen([str(w/'c'),name,str(w/'data')],stdout=f)
        try: rc=proc.wait(timeout=limit)
        except subprocess.TimeoutExpired:proc.kill();proc.wait();rc='timeout'
    values=[tuple(map(int,l.split())) for l in (w/'out').read_text().splitlines()]
    print(name,rc,len(values),round(time.monotonic()-t,1),flush=True)
    if values:
        lo=min(v for _,v in values);hi=max(v for _,v in values)
        print('min',lo,'wirings',sum(weights[i] for i,v in values if v==lo),'parameters',next(params[i] for i,v in values if v==lo),
              'max',hi,'wirings',sum(weights[i] for i,v in values if v==hi),'weighted sum',sum(weights[i]*v for i,v in values),flush=True)
```

