```python
from itertools import product
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import primerange

n, t = 8201, 2563
ps = list(reversed(list(primerange(4101, n-t+1))))[:5]
assert ps == [5623, 5591, 5581, 5573, 5569]
B = [1]
for k in range(n//2):
    B.append(-B[-1]*(n-k)//(k+1))
C = [b*(n-2*k)**2 for k,b in enumerate(B)]
rows = []
for p in ps:
    e = n-p
    assert all(v%p == 0 for v in B[e+1:])
    rows.append(([v%p for v in B[t:e+1]], [v%p for v in C[t:e+1]]))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

p = ps[0]
b,c = rows[0]
cut = 8
right = {}
for v in product((-1,0,1), repeat=len(b)-cut):
    key = dot(v,b[cut:])%p, dot(v,c[cut:])%p
    right.setdefault(key,[]).append(v)
prefixes = []
for v in product((-1,0,1), repeat=cut-1):
    a = (1,)+v
    key = -dot(a,b)%p, -dot(a,c)%p
    prefixes.extend(a+w for w in right.get(key,()))
assert len(prefixes) == 1
prefix = prefixes[0]
print("5623: unique prefix at indices 2563..2578:",prefix,flush=True)

# Join the 32 new trits at 5591 as 17 + 15. Carry the 5581 residues
# alongside them, so a 5591 match need not be decoded unless it passes 5581.
src = r'''
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
struct Row {
    int p,w;
    vector<int> b,c;
    unordered_multimap<int,int> suffix;
    uint64_t count=0;
};
struct Sum {int x,y,u,v;};
vector<Row> rows(4);
vector<int> a,head,link;
vector<Sum> high,low;
int h,cut,mid,w;
int mod(int x,int p){int r=x%p;return r<0?r+p:r;}
int key(int x,int y,int p){return mod(x,p)*p+mod(y,p);}
void decode(int code,int l,int r){
    while(r>l){a[--r]=code%3-1;code/=3;}
}
void parts(vector<Sum>& out,int j,int end,Sum s){
    if(j==end){out.push_back(s);return;}
    for(int z=-1;z<=1;++z)parts(out,j+1,end,{
        s.x+z*rows[0].b[j],s.y+z*rows[0].c[j],
        s.u+z*rows[1].b[j],s.v+z*rows[1].c[j]});
}
void table(int i,int j,int x,int y,int code){
    Row &r=rows[i];
    if(j==r.w){r.suffix.emplace(key(x,y,r.p),code);return;}
    for(int z=-1;z<=1;++z)table(i,j+1,x+z*r.b[j],y+z*r.c[j],3*code+z+1);
}
bool valid(int i){
    Row &r=rows[i];int x=0,y=0;
    for(int j=0;j<r.w;++j){x+=a[j]*r.b[j];y+=a[j]*r.c[j];}
    return a[0]==1 && x%r.p==0 && y%r.p==0;
}
void later(int i){
    if(i==4){
        if(rows.back().count<=4){
            cout<<"Surviving prefix: ";
            for(int z:a)cout<<char('0'+z+1);
            cout<<"\n";
        }
        return;
    }
    Row &r=rows[i];int prev=rows[i-1].w,x=0,y=0;
    for(int j=0;j<prev;++j){x+=a[j]*r.b[j];y+=a[j]*r.c[j];}
    auto match=r.suffix.equal_range(key(-x,-y,r.p));
    for(auto it=match.first;it!=match.second;++it){
        decode(it->second,prev,r.w);++r.count;
        if(!valid(i)){cerr<<"invalid later match\n";exit(2);}
        later(i+1);
    }
}
void probe(int j,Sum s){
    if(j<cut){
        for(int z=-1;z<=1;++z){
            a[j]=z;
            probe(j+1,{s.x+z*rows[0].b[j],s.y+z*rows[0].c[j],
                       s.u+z*rows[1].b[j],s.v+z*rows[1].c[j]});
        }
        return;
    }
    Row &r=rows[1];
    for(int id=head[key(-s.x,-s.y,5591)];id>=0;id=link[id]){
        ++rows[0].count;
        const Sum &g=high[id/2187], &l=low[id%2187];
        int target=key(-s.u-g.u-l.u,-s.v-g.v-l.v,5581);
        auto match=r.suffix.equal_range(target);
        for(auto it=match.first;it!=match.second;++it){
            decode(id,cut,w);decode(it->second,w,r.w);++r.count;
            if(!valid(0)||!valid(1)){cerr<<"invalid fused match\n";exit(3);}
            later(2);
        }
    }
}
int main(){
    for(Row &r:rows){
        cin>>r.p>>r.w;r.b.resize(r.w);r.c.resize(r.w);
        for(int &x:r.b)cin>>x;
        for(int &x:r.c)cin>>x;
    }
    a.resize(rows.back().w);
    cin>>h;for(int j=0;j<h;++j)cin>>a[j];
    w=rows[0].w;cut=w-15;mid=w-7;
    if(!cin || w-h!=32 || cut-h!=17 || rows[0].p!=5591 || rows[1].p!=5581)return 4;
    for(int i=1;i<4;++i)table(i,rows[i-1].w,0,0,0);
    parts(high,cut,mid,{});parts(low,mid,w,{});
    if(high.size()!=6561 || low.size()!=2187)return 5;
    head.assign(5591*5591,-1);link.resize(high.size()*low.size());
    int id=0;
    for(Sum g:high)for(Sum l:low){
        int k=key(g.x+l.x,g.y+l.y,5591);
        link[id]=head[k];head[k]=id++;
    }
    Sum s{};
    for(int j=0;j<h;++j){
        s.x+=a[j]*rows[0].b[j];s.y+=a[j]*rows[0].c[j];
        s.u+=a[j]*rows[1].b[j];s.v+=a[j]*rows[1].c[j];
    }
    probe(h,s);
    for(Row &r:rows)cout<<r.p<<" "<<r.count<<"\n";
}
'''
fields = []
for p,(b,c) in zip(ps[1:],rows[1:]):
    fields.extend([p,len(b),*b,*c])
fields.extend([len(prefix),*prefix])
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"join")
    cc = which("g++") or which("clang++") or which("c++")
    run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
        input=src,text=True,check=True)
    start = monotonic()
    q = run([exe],input=" ".join(map(str,fields)),text=True,
            capture_output=True,timeout=240)
    print("Return code:",q.returncode,"seconds:",round(monotonic()-start,2))
    print(q.stdout,end="")
    if q.stderr:
        print(q.stderr)
    q.check_returncode()
```
