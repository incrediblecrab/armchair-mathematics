```python
from itertools import permutations, product
from functools import lru_cache
from collections import Counter
import os, shutil, subprocess, tempfile
import numpy as np

raw = [
("1012343/2134013/1340132/2403131/1233410/2311304/5121221","5456745/6554451/5544376/6441535/5615434/6135344/5565225"),
("1032143/0312431/3102314/2225111/3411032/4131320/1341203","5456547/4552475/5342734/6623335/7455452/4573324/5143245"),
("1212125/2112251/1122512/2225111/5211212/2151122/1521221","5454567/4554615/5566552/4641553/7453234/6515544/5143643"),
("1212125/2112251/1122512/2225111/5211212/2151122/1521221","5454567/6536235/5524734/4641335/7453452/4575524/5143425")]
J = tuple(range(1,8))
units = (1,2,4,7,8,11,13,14)
V = np.array([tuple(t*s for t,s in zip(p,(1,)+ss))
              for p in permutations(J) for ss in product((1,-1),repeat=6)],dtype=np.int16)
def signed(x):
    return (x+7)%15-7
def vcanon(x):
    return min(tuple((1 if signed(u*x[0])>0 else -1)*signed(u*t) for t in x)
               for u in (1,2,4,7))
@lru_cache(None)
def canon(k):
    d,n=k
    return min((((u*d)%15,tuple(n[(pow(u,-1,15)*r)%15-1] for r in range(1,15))),u)
               for u in units if (u*d)%15<8)
def special(k):
    n=k[1]
    return any(n[j]*n[13-j]==6 for j in range(7))

# Keep the actual common displacement labels for every profile.
profiles=[]
for typ,(hs,az) in enumerate(raw):
    H=np.array([list(map(int,r)) for r in hs.split('/')])
    A=np.array([list(map(int,r)) for r in az.split('/')])-4
    m=(-V @ A.T)%15
    ds=np.minimum(m,15-m)
    ok=np.all(np.sort(ds,axis=1)==J,axis=1)
    for i,j in zip(*np.where(H*H-A*A==24)):
        ok &= ds[:,i]==np.abs(V[:,j])
    labels={vcanon(tuple(map(int,x))) for x in V[ok]}
    assert 4*len(labels)==int(ok.sum())==2820
    for x in sorted(labels):
        full=[]
        for h,a in zip(H,A):
            residue=(-sum(int(b)*t for b,t in zip(a,x)))%15
            d=min(residue,15-residue)
            row_sign=1 if d==residue else -1
            n=[0]*14
            for z,b,t in zip(h,a,x):
                r=(row_sign*t)%15
                n[r-1]=int(z+b)//2
                n[14-r]=int(z-b)//2
            assert -sum(r*c for r,c in enumerate(n,1))%15==d
            full.append((d,tuple(n)))
        assert sorted(d for d,n in full)==list(J) and sum(map(special,full))==1
        profiles.append((typ,tuple(sorted(full))))

# An incompatible pair suffices even without lifting the other five rows.
# Select the six-cross row and the most frequently reusable ordinary row.
freq=Counter(canon(k)[0] for _,p in profiles for k in p if not special(k))
def selected(p):
    a=next(k for k in p if special(k))
    b=min((k for k in p if k!=a),key=lambda k:(-freq[canon(k)[0]],canon(k)[0],k))
    return a,b
jobs=[(t,p,*selected(p)) for t,p in profiles]
keys=sorted({canon(k)[0] for _,_,a,b in jobs for k in (a,b)})
print("label representatives per type:",sorted(Counter(t for t,p in profiles).items()),
      "distinct normalized rows selected:",len(keys),flush=True)

# Enumerate actual endpoints, retaining EVERY realization even when several
# last-cell choices have the same coverage mask.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Sub {int m,dist;};
struct Opt {U mask;int x,y;};
struct Cell {
    int j;
    array<int,4> cost;
    vector<Opt> opt;
    unordered_multimap<U,int> bymask;
};
vector<Sub> sub[5];
map<array<int,4>,Cell> cache;
int ad(int a,int b){int x=abs(a-b);return min(x,15-x);}
int rot(int m,int j){return ((m<<j)|(m>>(15-j)))&32767;}
Cell* cell(int d,int j,int a,int b){
    array<int,4> key={d,j,a,b};
    auto it=cache.find(key);
    if(it!=cache.end())return &it->second;
    Cell& c=cache[key];
    c.j=j;c.cost={a+b,a+b,a*(a-1)/2+b*(b-1)/2,a*b};
    for(auto X:sub[a])for(auto Y:sub[b]){
        if((X.m&Y.m)||(X.dist&Y.dist))continue;
        int xp=rot(X.m,j),yp=rot(Y.m,j);
        int start=X.m|yp,end=xp|Y.m;
        if((X.m&yp)||(xp&Y.m)||(start&1)||(end&(1<<d)))continue;
        int cross=0;bool ok=true;
        for(int p=X.m;p&&ok;p&=p-1)for(int q=Y.m;q;q&=q-1){
            int z=ad(__builtin_ctz(p),__builtin_ctz(q)),bit=1<<(z-1);
            if(z==d||(cross&bit)){ok=false;break;}
            cross|=bit;
        }
        if(!ok)continue;
        U m=U(start)|(U(end)<<15)|(U(X.dist|Y.dist)<<30)|(U(cross)<<37);
        c.bymask.emplace(m,c.opt.size());c.opt.push_back({m,X.m,Y.m});
    }
    return &c;
}
U full;
int D;
vector<Cell*> ord;
const Opt* path[7];
void emit(){
    const char* hex="0123456789abcdef";
    char p[17]={};p[0]='f';p[15]=hex[D];
    for(int i=0;i<(int)ord.size();i++){
        int j=ord[i]->j;
        for(int x=path[i]->x;x;x&=x-1){
            int v=__builtin_ctz(x);p[v]=hex[(v+j)%15];
        }
        for(int y=path[i]->y;y;y&=y-1){
            int v=__builtin_ctz(y);p[(v+j)%15]=hex[v];
        }
    }
    cout<<' '<<p;
}
void visit(int i,U used){
    auto c=ord[i];
    if(i+1==(int)ord.size()){
        auto rg=c->bymask.equal_range(full^used);
        for(auto it=rg.first;it!=rg.second;++it){
            path[i]=&c->opt[it->second];emit();
        }
        return;
    }
    for(auto& o:c->opt)if(!(o.mask&used)){
        path[i]=&o;visit(i+1,used|o.mask);
    }
}
double bin(int n,int k){
    if(k>n)return 0;
    double x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;
}
int main(){
    for(int m=0;m<32768;m++){
        int n=__builtin_popcount((unsigned)m);
        if(n>4)continue;
        int dist=0;bool ok=true;
        for(int p=m;p;p&=p-1)for(int q=p&(p-1);q;q&=q-1){
            int b=1<<(ad(__builtin_ctz(p),__builtin_ctz(q))-1);
            if(dist&b)ok=false;dist|=b;
        }
        if(ok)sub[n].push_back({m,dist});
    }
    while(cin>>D){
        array<int,14> n;for(auto& x:n)cin>>x;
        vector<Cell*> cs;
        for(int j=1;j<=7;j++)if(n[j-1]+n[14-j])
            cs.push_back(cell(D,j,n[j-1],n[14-j]));
        cout<<D;
        if(all_of(cs.begin(),cs.end(),[](Cell* c){return !c->opt.empty();})){
            int K=cs.size(),M=(1<<K)-1;
            double pop[128]={},best[128];int take[128]={};
            array<int,4> cap={14,14,7,6};
            pop[0]=1;
            for(int s=1;s<=M;s++){
                int i=__builtin_ctz((unsigned)s),t=s^(1<<i);
                pop[s]=pop[t]*cs[i]->opt.size();
                for(int h=0;h<4;h++){
                    int rem=cap[h];
                    for(int l=0;l<K;l++)if(t&(1<<l))rem-=cs[l]->cost[h];
                    pop[s]*=bin(rem,cs[i]->cost[h])/bin(cap[h],cs[i]->cost[h]);
                }
            }
            best[M]=0;
            for(int s=M-1;s>=0;s--){
                best[s]=1e100;
                for(int i=0;i<K;i++)if(!(s&(1<<i))){
                    int t=s|(1<<i);
                    double w=best[t]+pop[s]*(t==M?1:cs[i]->opt.size());
                    if(w<best[s]){best[s]=w;take[s]=i;}
                }
            }
            ord.clear();
            for(int s=0;s<M;){int i=take[s];ord.push_back(cs[i]);s|=1<<i;}
            full=U(32766)|(U(32767^(1<<D))<<15)|(U(127)<<30)|(U(127^(1<<(D-1)))<<37);
            visit(0,0);
        }
        cout<<'\n';
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"lift")
    subprocess.run([shutil.which("g++") or "clang++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   input=cpp,text=True,check=True)
    data=''.join(' '.join(map(str,(d,*n)))+'\n' for d,n in keys)
    lines=subprocess.run([exe],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
assert len(lines)==len(keys)

def conjugate(p, f):
    q=[None]*16
    for i,y in enumerate(p):
        q[f[i]]=f[y]
    return tuple(q)
def inverse(p):
    return tuple(p.index(j) for j in range(16))
def arc(p):
    return sum(1<<(16*i+y) for i,y in enumerate(p))
shifts=[tuple((i+t)%15 for i in range(15))+(15,) for t in range(15)]
@lru_cache(maxsize=16384)
def develops(p):
    return tuple(arc(conjugate(p,f)) for f in shifts)
def check(k,p):
    d,n=k
    assert sorted(p)==list(range(16)) and p[0]==15 and p[15]==d
    co=Counter((p[i]-i)%15 for i in range(1,15))
    assert tuple(co[r] for r in range(1,15))==n
    m=arc(p)
    assert [(m&q).bit_count() for q in develops(p)]==[16]+[1]*14
    assert [(m&q).bit_count() for q in develops(inverse(p))]==[0]+[1]*14

seeds={}
for k,line in zip(keys,lines):
    d,*ss=line.split()
    assert int(d)==k[0] and len(set(ss))==len(ss)
    seeds[k]=[tuple(int(c,16) for c in s) for s in ss]
    for p in seeds[k]:
        check(k,p)
@lru_cache(None)
def restore(k):
    ck,u=canon(k)
    w=pow(u,-1,15)
    f=tuple((w*i)%15 for i in range(15))+(15,)
    ans=tuple(conjugate(p,f) for p in seeds[ck])
    for p in ans:
        check(k,p)
    return ans
print("exact seeds on selected normalized rows:",sum(map(len,seeds.values())),
      "nonempty rows:",sum(bool(s) for s in seeds.values()),flush=True)

@lru_cache(None)
def test(a,b):
    # Test in a single common coordinate system, never between the two
    # independently normalized representatives.
    aa,bb=restore(a),restore(b)
    direct=both=0
    for p in aa:
        pos,neg=develops(p),develops(inverse(p))
        for q in bb:
            m=arc(q)
            if all((m&x).bit_count()==1 for x in pos):
                direct+=1
                both+=all((m&x).bit_count()==1 for x in neg)
    return len(aa),len(bb),direct,both

stats=[[0]*8 for _ in raw]
survivors=[]
for t,p,a,b in jobs:
    na,nb,direct,both=test(a,b)
    add=(1,not na,bool(na) and not nb,bool(na*nb),na*nb,direct,both,bool(both))
    stats[t]=[h+z for h,z in zip(stats[t],add)]
    if both:
        survivors.append((t,p,a,b,both))
print("type: labels, empty special, only ordinary empty (special live), both live, "
      "seed pairs, pass 15 direct, pass all 30, surviving labels")
for t,st in enumerate(stats):
    print(t,st)
print("survivors:",len(survivors),"first:",survivors[:1])
```
