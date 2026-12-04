```python
import base64, zlib, subprocess, tempfile
from pathlib import Path
from bisect import bisect_left
from math import isqrt
from collections import Counter
import numpy as np

encoded = "c-oy*OAf*y5FJ_*S!oYoqQ`Jy)TPJpCgo@xg(Gyy!r+&L0&gbNmyi_Z0gu<2A^Jg61-B)D!+Qi;gd4eR?t8>CU=1_B8hB*7JAo*~&RhT}GSB$2fjfe9sc*0^NDd`vK4dP1L#m?GEA&w4tQC>nFZ=&J?Xvj@Sp!(Z%#Q{EbKO^gC&cWUi;Q(HPSFkv{VL2VE^Tl!9WaPI#fPTiIj5G2Dw8JVAXAkb?#j$JbhxjeYGjyl9b~%oe+A>4dP|fY;_Hqr4I{tQH8`0Lkb0Te6N?sPQaZc<JkKZU"
hard = np.unpackbits(np.frombuffer(zlib.decompress(base64.b85decode(encoded)), np.uint8),
                     bitorder="little")[:3*4093].reshape(3,4093).copy()
assert hard.sum(axis=1).tolist() == [103,104,106]
n,end = 8213,4092
R = [n-p for p in range(n,4106,-1) if all(p%d for d in range(2,isqrt(p)+1))]
jobs = [(int(z),int(t)) for z,t in zip(*np.nonzero(hard))]
def order(job):
    z,t = job
    j=bisect_left(R,t)
    return (R[j]-R[j-1],R[j],-t,z)
jobs.sort(key=order)

# Each prime sees only the prefix through n-p. Stream its matching assignments
# directly into the next join; in particular, do not store millions of prefixes.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
struct V { int x,h; };
inline int red(int a,int p){return a<0?a+p:(a>=p?a-p:a);}
inline V add(V a,V b,int p){return {red(a.x+b.x,p),red(a.h+b.h,p)};}
inline V sub(V a,V b,int p){return {red(a.x-b.x,p),red(a.h-b.h,p)};}
const int N=8213,E=4092,DEP=7;
U pw[42];
vector<int> rs;
map<int,vector<V>> rows;
const vector<V>& row(int p){
    auto &w=rows[p];
    if(!w.empty())return w;
    int r=N-p,e=min(r,E);
    vector<int> inv(e+1,1);
    for(int k=2;k<=e;k++)inv[k]=p-(p/k)*inv[p%k]%p;
    w.resize(e+1);w[0]={1,0};w[1].h=p-1;
    for(int k=0;k<e;k++)
        w[k+1].x=(p-(U)w[k].x*(r-k)*inv[k+1]%p)%p;
    for(int k=1;k<e;k++)
        w[k+1].h=(p-(U)w[k].h*(r-1-k)*inv[k]%p)%p;
    return w;
}
struct Entry{int key,next;};
struct Table{
    int p,mask,used=0;
    vector<int> head;
    vector<Entry> ent;
    void put(const vector<V>&w,int k,int d,V v){
        if(!d){
            int key=v.x*p+v.h,slot=key&mask;
            ent[used]={key,head[slot]};head[slot]=used++;
            return;
        }
        put(w,k-1,d-1,sub(v,w[k],p));
        put(w,k-1,d-1,v);
        put(w,k-1,d-1,add(v,w[k],p));
    }
    Table(int prime,int e,int d):p(prime){
        int sz=1;while(2*sz<=(int)pw[d])sz*=2;
        mask=sz-1;head.assign(sz,-1);ent.resize(pw[d]);
        put(row(p),e,d,{0,0});assert(used==(int)pw[d]);
    }
};
map<pair<int,int>,shared_ptr<Table>> memo;
U mem=0;
shared_ptr<Table> gettab(int p,int e,int d){
    auto key=make_pair(p,d);
    auto it=memo.find(key);if(it!=memo.end())return it->second;
    U sz=12*pw[d];
    if(mem+sz>270000000){memo.clear();mem=0;}
    mem+=sz;
    return memo[key]=make_shared<Table>(p,e,d);
}
struct Stage{
    int p,e,start,g,l;
    vector<vector<vector<V>>> lut;
    shared_ptr<Table> tab;
    V fixed{0,0};
    double nextlog;
    U hits=0;
};
array<unique_ptr<Stage>,DEP> st;
array<U,DEP> code;
int z,t,c,y,j0,maxdepth,ntail;
U probes;
using Clock=chrono::steady_clock;
Clock::time_point deadline;
struct Limit{};
bool expired(){return Clock::now()>=deadline;}
Stage& prepare(int d){
    if(st[d])return *st[d];
    auto s=make_unique<Stage>();
    int raw=rs.at(j0+d),p=s->p=N-raw,e=s->e=min(raw,E);
    const auto &w=row(p);
    s->start=d?st[d-1]->e+1:t+1;
    int g=s->g=e-s->start+1;
    assert(g>=0 && g<=35);
    double ls=d?st[d-1]->nextlog:0;
    int right=min({g,15,(int)floor((g+ls)/2+0.5)});
    s->l=g-right;
    s->nextlog=max(0.0,ls+g-2*log((double)p)/log(3.0));
    s->tab=gettab(p,e,right);
    if(c)for(int k=0;k<t;k++)s->fixed=add(s->fixed,w[k],p);
    if(y==1)s->fixed=add(s->fixed,w[t],p);
    if(y==-1)s->fixed=sub(s->fixed,w[t],p);
    for(int i=0;i<d;i++){
        s->lut.emplace_back();
        for(int k=st[i]->start;k<=st[i]->e;k+=7){
            vector<V> a(1,V{0,0});
            for(int j=k;j<=min(st[i]->e,k+6);j++){
                int m=a.size();a.resize(3*m);
                for(int u=0;u<m;u++){
                    V v=a[u];
                    a[2*m+u]=add(v,w[j],p);a[m+u]=v;a[u]=sub(v,w[j],p);
                }
            }
            s->lut.back().push_back(move(a));
        }
    }
    st[d]=move(s);return *st[d];
}
void visit(int d);
void walk(int d,Stage&s,const vector<V>&w,int k,int l,V target,U id){
    if(l){
        walk(d,s,w,k-1,l-1,add(target,w[k],s.p),3*id);
        walk(d,s,w,k-1,l-1,target,3*id+1);
        walk(d,s,w,k-1,l-1,sub(target,w[k],s.p),3*id+2);
        return;
    }
    if((++probes&262143)==0 && (expired() || probes>230000000))throw Limit{};
    auto &tab=*s.tab;int key=target.x*s.p+target.h;
    for(int i=tab.head[key&tab.mask];i!=-1;i=tab.ent[i].next){
        if(tab.ent[i].key!=key)continue;
        code[d]=id+pw[s.l]*i;
        if(!s.hits++){
            V v=s.fixed;
            for(int j=0;j<=d;j++){
                U a=code[j];
                for(int b=st[j]->start;b<=st[j]->e;b++,a/=3){
                    if(a%3==0)v=sub(v,w[b],s.p);
                    if(a%3==2)v=add(v,w[b],s.p);
                }
                assert(a==0);
            }
            assert(v.x==0 && v.h==0);
        }
        if(s.e==E){
            if(++ntail>1000)throw Limit{};
            string tail(1,"-0+"[y+1]);
            for(int j=0;j<=d;j++){
                U a=code[j];for(int b=0;b<st[j]->g;b++,a/=3)tail+="-0+"[a%3];
            }
            cout<<"TAIL "<<z<<" "<<t<<" "<<tail<<"\n";
        }else visit(d+1);
    }
}
void visit(int d){
    if(d==DEP)throw Limit{};
    maxdepth=max(maxdepth,d+1);
    Stage &s=prepare(d);
    V v=s.fixed;
    for(int j=0;j<d;j++){
        U a=code[j];
        for(auto &lut:s.lut[j]){
            v=add(v,lut[a%2187],s.p);a/=2187;
        }
        assert(!a);
    }
    walk(d,s,row(s.p),s.start+s.l-1,s.l,sub({0,0},v,s.p),0);
}
int main(){
    pw[0]=1;for(int i=1;i<=38;i++)pw[i]=3*pw[i-1];
    for(int p=N;p>4106;p--){
        bool ok=true;for(int k=2;k*k<=p;k++)if(p%k==0){ok=false;break;}
        if(ok)rs.push_back(N-p);
    }
    deadline=Clock::now()+chrono::seconds(250);
    int last=-1;
    while(cin>>z>>t && !expired()){
        j0=lower_bound(rs.begin(),rs.end(),t)-rs.begin();
        for(auto &s:st)s.reset();
        if(j0!=last){memo.clear();mem=0;last=j0;}
        c=(z!=0);y=1-z;maxdepth=ntail=0;probes=0;
        try{
            visit(0);
            cout<<"OK "<<z<<" "<<t<<" "<<maxdepth;
            for(int i=0;i<maxdepth;i++)cout<<" "<<st[i]->hits;
            cout<<"\n";
        }catch(const Limit&){cout<<"DEFER "<<z<<" "<<t<<" "<<maxdepth<<"\n";}
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"join.cpp"; exe=Path(tmp)/"join"
    f.write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
    run=subprocess.run([str(exe)],input="".join(f"{z} {t}\n" for z,t in jobs),
                       text=True,stdout=subprocess.PIPE,timeout=275,check=True)
stats=Counter()
records={}
tails=[]
for line in run.stdout.splitlines():
    tag,sz,st,*rest=line.split()
    z,t=int(sz),int(st)
    if tag=="OK":
        d,*hits=map(int,rest)
        assert len(hits)==d and hard[z,t]
        records[z,t]=hits
        hard[z,t]=0
        stats[z,d]+=1
    elif tag=="TAIL":
        tails.append((z,t,rest[0]))
    else:
        assert tag=="DEFER"
        print(line)
if tails:
    B,H=[1],[0,-1]
    for k in range(end):
        B.append(-B[-1]*(n-k)//(k+1))
    for k in range(1,end):
        H.append(-H[-1]*(n-1-k)//k)
    for z,t,s in tails:
        a=[int(z!=0)]*t+["-0+".index(x)-1 for x in s]
        assert len(a)==end+1 and a[t]==1-z
        if a[2053]==a[2054] and all(sum(x*v for x,v in zip(a,w))==0 for w in (B,H)):
            print("EXACT ASYMMETRY:",z,t,s,"followed by fourteen zeros")
print("Additional exhausted branches by (case, last join depth):",sorted(stats.items()))
print("Complete modular tails checked:",len(tails))
for z in range(3):
    if (z,2591) in records:
        print("t=2591, case",z,"successive match counts:",records[z,2591])
print("Still unresolved:",hard.sum(axis=1).tolist())
if hard.any():
    print(base64.b85encode(zlib.compress(np.packbits(hard.ravel(),bitorder="little").tobytes(),9)).decode())
```
