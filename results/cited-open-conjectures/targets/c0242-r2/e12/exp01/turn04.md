```python
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess

n, h = 8195, 4097
cuts = [r for r in range(5, h+1)
        if all((n-r) % i for i in range(2, isqrt(n-r)+1))]
workdir = TemporaryDirectory()
src = Path(workdir.name) / "join.cpp"
exe = Path(workdir.name) / "join"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
struct V {int x,y;};
struct Entry {int key,next;};
struct Stage {
    int a,r,p,cut,mask,idx=0;
    U mul=1,count=0,word=0;
    vector<V> coeff;
    vector<int> head;
    vector<Entry> ent;
    vector<vector<array<V,243>>> tab;
};
vector<Stage> stages;
int mod(int x,int p){return x<0?x+p:(x>=p?x-p:x);}
V plusv(V a,V b,int p){return {mod(a.x+b.x,p),mod(a.y+b.y,p)};}
V minusv(V a,V b,int p){return {mod(a.x-b.x,p),mod(a.y-b.y,p)};}
U pow3(int k){U a=1;while(k--)a*=3;return a;}
void build(Stage& s,int j,V x){
    if(j<s.cut){
        int i=s.idx++, key=x.x*s.p+x.y, b=key&s.mask;
        s.ent[i]={key,s.head[b]};s.head[b]=i;
        return;
    }
    V v=s.coeff[j];
    build(s,j-1,x);build(s,j-1,plusv(x,v,s.p));build(s,j-1,minusv(x,v,s.p));
}
void visit(int i,bool nz);
void probe(int i,int j,V x,U code,bool nz){
    Stage& s=stages[i];
    if(j>=0){
        V v=s.coeff[j];
        probe(i,j-1,x,3*code,nz);
        probe(i,j-1,plusv(x,v,s.p),3*code+1,nz);
        probe(i,j-1,minusv(x,v,s.p),3*code+2,nz);
        return;
    }
    int key=(x.x?s.p-x.x:0)*s.p+(x.y?s.p-x.y:0);
    for(int k=s.head[key&s.mask];k!=-1;k=s.ent[k].next){
        if(s.ent[k].key!=key)continue;
        U z=code+s.mul*(U)k;
        if(!nz && z){
            U t=z;while(t%3==0)t/=3;
            if(t%3==2)continue;
        }
        ++s.count;s.word=z;
        if(i+1<(int)stages.size())visit(i+1,nz || z);
    }
}
void visit(int i,bool nz){
    Stage& s=stages[i];V x{0,0};
    if(nz){
        for(int j=0;j<i;++j){
            U z=stages[j].word;
            for(auto& t:s.tab[j]){
                if(!z)break;
                V v=t[z%243];z/=243;x.x+=v.x;x.y+=v.y;
            }
        }
        x.x%=s.p;x.y%=s.p;
    }
    probe(i,s.cut-1,x,0,nz);
}
int main(int argc,char**argv){
    int base=atoi(argv[1]),a=base;
    for(int arg=2;arg<argc;arg+=2){
        int r=atoi(argv[arg]),right=atoi(argv[arg+1]),w=r-a+1,p=8195-r;
        if(w>39 || right>16 || right>w || (r&1))return 2;
        Stage s;s.a=a;s.r=r;s.p=p;s.cut=w-right;s.mul=pow3(s.cut);
        vector<int> inv(r-base+2,1);
        for(int j=2;j<(int)inv.size();++j)inv[j]=p-(long long)(p/j)*inv[p%j]%p;
        vector<V> C(r-base+1);
        int v=1;
        for(int k=r;k>=base;--k){
            C[k-base]={v,(int)((long long)v*k*(8195-k)%p)};
            if(k>base)v=(long long)(p-v)*k%p*inv[r-k+1]%p;
        }
        s.coeff.assign(C.begin()+(a-base),C.end());
        for(auto& old:stages){
            vector<array<V,243>> look;
            for(int j=old.a;j<=old.r;j+=5){
                array<V,243> T{};
                for(int d=0;d<243;++d){
                    int z=d;
                    for(int e=0;e<5 && j+e<=old.r;++e,z/=3){
                        int t=z%3;
                        if(t==1)T[d]=plusv(T[d],C[j+e-base],p);
                        if(t==2)T[d]=minusv(T[d],C[j+e-base],p);
                    }
                }
                look.push_back(T);
            }
            s.tab.push_back(move(look));
        }
        int size=(int)pow3(right),b=1;
        while(b<size)b*=2;
        s.mask=b-1;s.head.assign(b,-1);s.ent.resize(size);
        build(s,w-1,{0,0});
        if(s.idx!=size)return 3;
        stages.push_back(move(s));a=r+1;
    }
    visit(0,false);
    for(auto& s:stages)cout<<s.count<<" ";
    cout<<endl;
}
''')
subprocess.run(["g++", "-std=c++17", "-O3", str(src), "-o", str(exe)], check=True)
start = monotonic()
a = 203
history = []
total = 0

def plan(a, rs):
    N = 1
    splits = []
    memory = 0
    predicted_work = 0
    for i,r in enumerate(rs):
        w = r+1-(a if i==0 else rs[i-1]+1)
        choices = []
        for j in range(min(15,w)+1):
            R = 3**j
            mem = 8*R+4*(1<<(R-1).bit_length())
            if mem+memory < 270_000_000:
                choices.append((1.6*R+N*3**(w-j),j,mem))
        cost,j,mem = min(choices)
        splits.append(j)
        predicted_work += cost
        memory += mem
        hits = (N if i else 0.5)*3**w/(n-r)**2
        N = 1+hits
    return splits, predicted_work, hits

# Verify the code and trit orientation against two independent previous cuts.
check = subprocess.check_output([str(exe),"49","72","12","78","6"],text=True)
assert list(map(int,check.split())) == [2175,1],check
print("independent implementation reproduced oriented counts at 72,78:",check.strip(),flush=True)
while a<=h and monotonic()-start<225:
    rs = [r for r in cuts if r>=a]
    if not rs:
        from math import comb
        from itertools import product
        assert h-a+1<=10
        col = [((-1)**k*comb(n,k),k*(n-k)) for k in range(a,h+1)]
        tail = [d for d in product((0,1,-1),repeat=len(col))
                if sum(t*v for t,(v,c) in zip(d,col))==0
                and sum(t*v*c for t,(v,c) in zip(d,col))==0]
        print("integer tail",a,h,"all signed solutions:",tail,flush=True)
        a=h+1
        break
    for m in range(1,min(10,len(rs))+1):
        block = rs[:m]
        splits,cost,hits = plan(a,block)
        if hits>=0.04 and m<len(rs) and m<10:
            continue
        if cost>1_400_000_000:
            print("large cluster deferred:",a,block,splits,"estimated probes/builds",int(cost),flush=True)
            break
        args = [str(exe),str(a)]+[str(t) for pair in zip(block,splits) for t in pair]
        try:
            out = subprocess.check_output(args,timeout=max(1,237-(monotonic()-start)),text=True)
        except subprocess.TimeoutExpired:
            print("time limit before completing cluster:",a,block,splits,flush=True)
            break
        counts = list(map(int,out.split()))
        assert len(counts)==m and min(counts)>=1
        total += 1
        if counts[-1]==1:
            history.extend(zip(block,counts))
            if a==203 or max(counts)>10000 or a//250 != block[-1]//250:
                print("forced through",block[-1],"from",a,"cuts and oriented prefix counts:",
                      list(zip(block,counts)),flush=True)
            a=block[-1]+1
            break
        if 1 in counts:
            t=max(i for i,c in enumerate(counts) if c==1)
            history.extend(zip(block[:t+1],counts[:t+1]))
            a=block[t]+1
            break
    else:
        print("modular survivors after longest attempted group",a,block,counts,flush=True)
        break
    if a<=block[0]:
        break
print("first undecided index:",a,"completed prime cuts since 203:",len(history),
      "peak oriented count:",max((c for r,c in history),default=1),
      "last cuts:",history[-10:],"completed joins:",total,flush=True)
workdir.cleanup()
```
