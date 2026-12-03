```python
import os, sys, pickle, subprocess, time
from pathlib import Path
w=Path('/tmp/pentagon_pack_w3_z4xuf')
sys.path.insert(0,str(w))
from experiment import *
for name,build in [('theta',theta),('cap',cap)]:
    with open(w/(name+'.pkl'),'rb') as f: rec=pickle.load(f)
    with open(w/(name+'.dat'),'wb') as f:
        for weight,p,q,_ in rec:
            D=distances(build(p,q))
            f.write(bytes(x for row in D for x in row))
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
using U=uint64_t;
struct Pat {array<U,4> c{},f{};};
int n; unsigned char D[64][64]; U nb[64][4]; int rad[4]={1,1,2,3};
bool ok(const Pat &a,const Pat &b){
    return !((a.f[0]&b.c[0])|(a.f[1]&b.c[1])|(a.f[2]&b.c[2])|(a.f[3]&b.c[3]));
}
Pat join(Pat a,const Pat& b){
    for(int k=0;k<4;k++){a.c[k]|=b.c[k]; a.f[k]|=b.f[k];} return a;
}
using VP=vector<Pat>;
VP pats(vector<int> a){
    // Put vertices with many already-assigned short constraints first.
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
VP pairs(const VP&a,const VP&b){
    VP v;for(auto &x:a)for(auto &y:b)if(ok(x,y))v.push_back(join(x,y));return v;
}
using Bits=vector<U>;
Bits compatible(const Pat&p,const VP&h){
    Bits b((h.size()+63)/64);for(unsigned i=0;i<h.size();i++)if(ok(p,h[i]))b[i/64]|=U(1)<<(i%64);return b;
}
bool intersects(const Bits&a,const Bits&b){
    for(unsigned i=0;i<a.size();i++)if(a[i]&b[i])return true;
    return false;
}
int mask(U v,const vector<int>&port){
    int m=0;for(unsigned j=0;j<port.size();j++)if(v>>port[j]&1)m|=1<<j;return m;
}
using Hist=array<int,16>;
vector<Hist> side(const VP&mid,const VP&core,const VP&hidden,const vector<int>&port){
    // port vertices belong to core. Each surviving core row counts once even
    // when several hidden colourings realize it.
    map<Bits,int> ids;vector<Bits> req;vector<int> mi;
    for(auto &m:mid){
        Bits b=compatible(m,hidden);
        auto it=ids.emplace(b,ids.size());
        if(it.second)req.push_back(b);
        mi.push_back(it.first->second);
    }
    vector<Hist> out(mid.size(),Hist{});
    for(auto &s:core){
        int bm=mask(s.c[3],port);Bits b=compatible(s,hidden);
        vector<unsigned char> works;bool any=false;
        for(auto &r:req){works.push_back(intersects(b,r));any|=works.back();}
        if(!any)continue;
        for(unsigned j=0;j<mid.size();j++)if(works[mi[j]] && ok(s,mid[j]))out[j][bm]++;
    }
    return out;
}
U countproj(bool theta){
    auto pen=[](int i){return pats(seq(5*i,5*i+5));};
    VP mid=pairs(pen(1),pen(4)), rc=pairs(pen(2),pen(3));
    auto left=cat(seq(0,5),seq(25,theta?34:44)),right=seq(10,20);
    if(!theta)right=cat(right,seq(44,58));
    vector<int>lp,rp;
    for(int a:left)for(int b:right){
        assert(D[a][b]>=3);
        if(D[a][b]==3){
            if(find(lp.begin(),lp.end(),a)==lp.end())lp.push_back(a);
            if(find(rp.begin(),rp.end(),b)==rp.end())rp.push_back(b);
        }
    }
    assert(lp.size()<=4 && rp.size()<=4);
    int nl=1<<lp.size(),nr=1<<rp.size();int ban[16]={};
    for(int r=0;r<nr;r++)for(unsigned i=0;i<lp.size();i++)for(unsigned j=0;j<rp.size();j++)
        if((r>>j&1) && D[lp[i]][rp[j]]==3)ban[r]|=1<<i;
    auto R=side(mid,rc,theta?VP(1):pats(seq(44,58)),rp);
    vector<Hist>L;
    if(theta){
        // Left side entirely hidden: different feasible left masks do NOT
        // count as distinct projections.
        VP h=pats(left);
        vector<int>ms;for(auto &p:h)ms.push_back(mask(p.c[3],lp));
        L.resize(mid.size(),Hist{});
        for(unsigned j=0;j<mid.size();j++)for(unsigned i=0;i<h.size();i++)
            if(!L[j][ms[i]] && ok(mid[j],h[i]))L[j][ms[i]]=1;
    }else{
        L=side(mid,pairs(pen(0),pen(5)),pats(seq(30,44)),lp);
    }
    U total=0;
    for(unsigned j=0;j<mid.size();j++)for(int r=0;r<nr;r++)if(R[j][r]){
        int num=0;for(int l=0;l<nl;l++)if(!(l&ban[r]))num+=L[j][l];
        total+=U(R[j][r])*(theta?(num!=0):num);
    }
    return total;
}
int main(int argc,char**argv){
    bool th=string(argv[1])=="theta";n=th?34:58;
    ifstream in(argv[2],ios::binary);
    for(int i=0;;i++){
        if(in.peek()==EOF)break;
        for(int j=0;j<n;j++){in.read((char*)D[j],n);assert(in);}
        for(int j=0;j<n;j++)for(int k=0;k<4;k++){
            nb[j][k]=0;for(int l=0;l<n;l++)if(D[j][l]<=rad[k])nb[j][k]|=U(1)<<l;
        }
        cout<<i<<" "<<countproj(th)<<endl;
    }
}
'''
(w/'count.cpp').write_text(cpp)
subprocess.run(['g++','-std=c++17','-O3','-o',str(w/'count'),str(w/'count.cpp')],check=True)
for name in ['theta','cap']:
    t=time.monotonic()
    with open(w/(name+'.out'),'w') as f:
        proc=subprocess.Popen([str(w/'count'),name,str(w/(name+'.dat'))],stdout=f)
        try: rc=proc.wait(timeout=110)
        except subprocess.TimeoutExpired:
            proc.kill();proc.wait();rc='timeout'
    rows=[tuple(map(int,line.split())) for line in (w/(name+'.out')).read_text().splitlines()]
    with open(w/(name+'.pkl'),'rb') as f: rec=pickle.load(f)
    print(name,rc,len(rows),'seconds',round(time.monotonic()-t,2),flush=True)
    if rows:
        imin,minval=min(rows,key=lambda a:a[1]);imax,maxval=max(rows,key=lambda a:a[1])
        print("range",minval,maxval,"min rep",rec[imin],"max index",imax,
              "weighted sum",sum(rec[i][0]*v for i,v in rows),flush=True)
```
