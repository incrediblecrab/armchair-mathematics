```python
from pathlib import Path
import tempfile, shutil, subprocess, sys
D = Path(tempfile.mkdtemp(prefix="twohub-", dir=".")).resolve()
print("workspace", D.name, "compiler", shutil.which("c++"), flush=True)

(D/"tables.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <memory>
using namespace std;
using U=uint32_t;
struct Row { int s; U w; };
struct Table {
    array<vector<Row>,64> r;
    array<U,64> any{};
};
static vector<unique_ptr<Table>> pool(1);
static U words[9][4];
static int cap[16];
static U tmp[64][4096];
static array<vector<int>,64> used;
static int col(int a,int b,int h=0){return a+4*b+16*h;}
static int sig(int a,int b,int h=0){return a+16*b+256*h;}
static void add(int c,int s,U w){
    if (!w) return;
    if(!tmp[c][s]) used[c].push_back(s);
    tmp[c][s]|=w;
}
static void finish(){
    pool[0]=make_unique<Table>();
    auto &t=*pool[0];
    for(int c=0;c<64;c++){
        auto &q=used[c]; auto &r=t.r[c];
        sort(q.rbegin(),q.rend());
        for(int s:q){
            U w=tmp[c][s]; tmp[c][s]=0;
            for(auto p:r) if((s&p.s)==s && !(w &= ~p.w)) break;
            if(w){r.push_back({s,w}); t.any[c]|=w;}
        }
        q.clear();
    }
}
extern "C" void init(const unsigned char *W){
    for(int i=0;i<32;i++) for(int j=0;j<8;j++) words[j][W[8*i+j]]|=U(1)<<i;
    for(int j=0;j<4;j++) words[8][j]=~U(0);
    for(int i=0;i<16;i++) cap[i]=__builtin_popcount((unsigned)i)>=3?15:i;
}
extern "C" int save(){
    pool.push_back(move(pool[0])); return (int)pool.size()-1;
}
extern "C" int subset(int I,int J){
    auto &a=*pool[I], &b=*pool[J];
    for(int c=0;c<64;c++) if(a.any[c]&~b.any[c]) return 0;
    for(int c=0;c<64;c++) for(auto p:a.r[c]){
        U w=p.w;
        for(auto q:b.r[c]){
            if(q.s<p.s) break;
            if((p.s&q.s)==p.s && !(w &= ~q.w)) break;
        }
        if(w) return 0;
    }
    return 1;
}
extern "C" int rows(int I){
    int n=0; for(auto &r:pool[I]->r)n+=r.size(); return n;
}
extern "C" void edge(int A,int B){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)
        add(col(a,b),sig(A==8?1<<b:15,B==8?1<<a:15),words[A][a]&words[B][b]);
    finish();
}
// Glue polygons AB,BC along B, adding AC. Degree of a private ear is two.
extern "C" void polygon(int I,int J,int mark,int ear){
    auto &l=*pool[I], &r=*pool[J];
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++){
        if(mark && (a==b||b==c||a==c))continue;
        int i=col(a,b),j=col(b,c);
        if(!(l.any[i]&r.any[j]))continue;
        for(auto p:l.r[i])for(auto q:r.r[j]){
            U w=p.w&q.w; if(!w)continue;
            int m=(p.s>>4&15)|(q.s&15);
            if(!mark && __builtin_popcount((unsigned)m)<(ear?2:3))continue;
            add(col(a,c),sig(mark?15:cap[(p.s&15)|(1<<c)],
                             mark?15:cap[(q.s>>4&15)|(1<<a)]),w);
        }
    }
    finish();
}
extern "C" void sector(int I,int mark){
    auto &t=*pool[I];
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int h=0;h<4;h++){
        if(mark && (a==b||a==h||b==h))continue;
        for(auto p:t.r[col(a,b)])
            add(col(a,b,h),sig(mark?15:cap[(p.s&15)|(1<<h)],
                               mark?15:cap[(p.s>>4&15)|(1<<h)],
                               mark?15:((1<<a)|(1<<b))),p.w);
    }
    finish();
}
extern "C" void chain(int I,int J){
    auto &l=*pool[I], &r=*pool[J];
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)for(int h=0;h<4;h++){
        int i=col(a,b,h),j=col(b,c,h);
        if(!(l.any[i]&r.any[j]))continue;
        for(auto p:l.r[i])for(auto q:r.r[j]){
            U w=p.w&q.w; if(!w)continue;
            if(cap[(p.s>>4&15)|(q.s&15)]!=15)continue;
            add(col(a,c,h),sig(p.s&15,q.s>>4&15,cap[(p.s>>8)|(q.s>>8)]),w);
        }
    }
    finish();
}
// The second arc is oriented Y to X. Only the two facial triangles touch HK.
extern "C" U close_arcs(int I,int J,int mark){
    U result=0;
    auto &l=*pool[I], &r=*pool[J];
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int h=0;h<4;h++)for(int k=0;k<4;k++){
        if((mark&1)&&(a==h||a==k||h==k))continue;
        if((mark&2)&&(b==h||b==k||h==k))continue;
        int i=col(a,b,h),j=col(b,a,k);
        if(!(l.any[i]&r.any[j]&~result))continue;
        for(auto p:l.r[i]){
            if(!mark && cap[(p.s>>8)|(1<<k)]!=15)continue;
            for(auto q:r.r[j]){
                U w=p.w&q.w&~result; if(!w)continue;
                if(!mark && cap[(q.s>>8)|(1<<h)]!=15)continue;
                if(!(mark&1) && cap[(p.s&15)|(q.s>>4&15)]!=15)continue;
                if(!(mark&2) && cap[(p.s>>4&15)|(q.s&15)]!=15)continue;
                result|=w;
            }
        }
    }
    return result;
}
''')
(D/"dp.py").write_text(r'''
from itertools import product,combinations
from collections import defaultdict, Counter, deque
from pathlib import Path
import ctypes as ct
import time, pickle
D=Path(__file__).resolve().parent
L=[tuple(map(int,f)) for f in "019 089 126 167 179 236 345 356 789".split()]
LM=[f for f in L if f not in [(0,8,9),(7,8,9)]]
LN=[{u for f in L if v in f for u in f if v!=u} for v in range(10)]
W=[]
for t in product(range(4),repeat=7):
    w=(0,)+t
    if tuple(dict.fromkeys(w))!=tuple(range(max(w)+1)):continue
    for extra in product(range(4),repeat=2):
        c=w+extra
        if all(len({c[u] for u in f})==3 for f in LM) and all(
            any(v in f for f in LM) or len({c[u] for u in LN[v]})>=min(3,len(LN[v]))
            for v in (8,9)):
            W.append(w);break
assert len(W)==32 and all(any(v in f for f in LM) for v in range(8))
T=ct.CDLL(str(D/"tables.so"))
T.close_arcs.restype=ct.c_uint32
T.init(bytes(v for w in W for v in w))
F={tuple(sorted(e)) for f in L for e in combinations(f,2) if max(e)<8 and abs(e[0]-e[1])!=1}
P=8
def bit(i):return 0 if i==P else 1<<i
def unit(i,j):return (i,j,bit(i)|bit(j))
units=[unit(i,i+1) for i in range(7)]+[unit(7,0),unit(7,P),unit(P,P),unit(P,0)]
def cat(u,v):
    a,b,m=u;d,c,n=v
    if b!=d or (m&n)!=bit(b) or (a==c and a!=P):return None
    return (a,c,m|n)
def opposite(u,v):
    a,b,m=u;c,d,n=v
    return b==c and a==d and (m|n)==255 and (m&n)==bit(a)|bit(b)
def legal(u):
    return tuple(sorted(u[:2])) not in F
arcs=set(units)
while True:
    new={cat(u,v) for u in arcs for v in units}-{None}
    if new<=arcs:break
    arcs.update(new)
arcs=sorted(arcs)
splits=[(u,v,cat(u,v)) for u in arcs for v in arcs if cat(u,v) is not None]
# Types are (E,N,S,C) for edge, nonempty polygon, single sector, chain >=2.
# A recipe includes child handles, so discarded representatives remain reconstructible.
class DP:
    def __init__(self):
        self.by=defaultdict(set);self.recipe={};self.count=Counter();self.q=deque()
    def insert(self,key,recipe):
        self.count['image',key[0]]+=1
        ids=self.by[key]
        if any(T.subset(i,0) for i in ids):return
        for i in list(ids):
            if T.subset(0,i):ids.remove(i)
        i=T.save();ids.add(i);self.recipe[i]=(key,recipe);self.q.append((key,i))
    def bases(self):
        for u in units:
            if legal(u):
                T.edge(*u[:2]);self.insert(('E',u),('edge',*u[:2]))
    def saturate(self,name):
        left=defaultdict(list);right=defaultdict(list)
        for u,v,z in splits:
            if name=='N' and legal(z):
                kinds=product('EN','EN')
            elif name=='C':
                kinds=product('SC','S')
            else:continue
            for A,B in kinds:
                left[A,u].append(((B,v),(name,z)))
                right[B,v].append(((A,u),(name,z)))
        done=set()
        self.q=deque((key,i) for key in list(self.by) for i in self.by[key])
        while self.q:
            key,i=self.q.popleft()
            if i not in self.by[key]:continue
            for rev,rules in enumerate((left[key],right[key])):
                for oth,target in rules:
                    for j in tuple(self.by[oth]):
                        a,b=(j,i) if rev else (i,j)
                        if (a,b) in done:continue
                        done.add((a,b))
                        if name=='N':
                            ear=key[0]==oth[0]=='E'
                            for m in range(2):
                                T.polygon(a,b,m,ear)
                                self.insert(target,('polygon',a,b,m))
                        else:
                            T.chain(a,b)
                            self.insert(target,('chain',a,b))
    def sectors(self):
        for (k,u),ids in list(self.by.items()):
            if k not in 'EN':continue
            for i in sorted(ids):
                for m in range(2):
                    T.sector(i,m);self.insert(('S',u),('sector',i,m))
    def stats(self,k):
        group=[i for (n,u),ids in self.by.items() if k==n for i in ids]
        print(k,'geometry',sum(bool(ids) for (n,u),ids in self.by.items() if k==n),
              'retained',len(group),'images',self.count['image',k],
              'max rows',max(map(T.rows,group),default=0),flush=True)
''')
compiler=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler:
    subprocess.run([compiler,"-std=c++17","-O3","-shared","-fPIC",str(D/"tables.cpp"),"-o",str(D/"tables.so")],check=True)
    sys.path.insert(0,str(D))
    from dp import DP,arcs,splits,opposite
    print("arc types, concatenations, oriented complementary types",len(arcs),len(splits),
          sum(opposite(a,b) for a in arcs for b in arcs),flush=True)
    d=DP();d.bases();d.stats('E');d.saturate('N');d.stats('N');d.sectors();d.stats('S')
```
