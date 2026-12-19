```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from collections import Counter
import subprocess, re, time
from pysat.solvers import Minisat22

W = """01010232 01012023 01012032 01012323 01020132 01021032 01023032 01023132
01201232 01202132 01203132 01203232 01210202 01210203 01210232 01210302
01210303 01212032 01212302 01212303 01213032 01213202 01213203 01213232
01230102 01230103 01230202 01230203 01231202 01231203 01232102 01232103""".split()
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using V=vector<unsigned>;using Q=uint64_t;using Tab=array<int,32>;
string W[]={WORDS};
struct Hash{size_t operator()(const V& v)const{
 Q h=1469598103934665603ull;for(auto x:v)h=(h^x)*1099511628211ull;return h;}};
unordered_map<V,int,Hash> pool;deque<V> rows;
int intern(V v){auto [it,f]=pool.emplace(v,rows.size());if(f)rows.push_back(move(v));return it->second;}
int sat[16];
struct Build{
 array<vector<int>,64> g;
 void add(int x,int y,int h,int a,int b,int c){
   auto &v=g[x+4*y+16*h];int z=sat[a]+16*sat[b]+256*sat[c];
   for(int t:v)if((t&z)==z)return;
   v.erase(remove_if(v.begin(),v.end(),[&](int t){return (t&z)==t;}),v.end());v.push_back(z);
 }
 int get(){V r;for(int k=0;k<64;k++){sort(g[k].begin(),g[k].end());
   for(int z:g[k])r.push_back((k<<12)+z);}return intern(move(r));}
};
enum Op{T,M,EAR,S,SM,C,H,HM,BASE};
Q key(int op,int a,int b){return (Q(op)<<58)|(Q(a)<<29)|Q(b);}
unordered_map<Q,int> memo;
int image(int op,int a,int b){
 if(!a||(!b&&(op<=EAR||op==C)))return 0;
 Q q=key(op,a,b);if(auto it=memo.find(q);it!=memo.end())return it->second;
 Build v;
 for(unsigned l:rows[a]){
   int x=(l>>12)&3,k=(l>>14)&3,h=(l>>16)&3,p=l&15,m=(l>>4)&15,u=(l>>8)&15;
   if(op==S||op==SM){
     for(int t=0;t<4;t++){
       bool mk=op==SM;if(mk&&(x==k||x==t||k==t))continue;
       v.add(x,k,t,mk?15:p|(1<<t),mk?15:m|(1<<t),mk?15:(1<<x)|(1<<k));
     }
   }else if(op==H||op==HM){
     bool mk=op==HM;if(mk?(x==k||x==h||k==h):u!=15)continue;
     v.add(x,k,0,mk?15:p|(1<<k),mk?15:m|(1<<x),0);
   }else for(unsigned r:rows[b]){
     if(int((r>>12)&3)!=k)continue;
     int y=(r>>14)&3,n=r&15,z=(r>>4)&15;
     if(op==C){
       if(int((r>>16)&3)!=h||sat[m|n]!=15)continue;
       v.add(x,y,h,p,z,u|((r>>8)&15));
     }else{
       bool mk=op==M;
       if(mk?(x==k||k==y||x==y):__builtin_popcount(unsigned(m|n))<(op==EAR?2:3))continue;
       v.add(x,y,0,mk?15:p|(1<<y),mk?15:z|(1<<x),0);
     }
   }
 }
 int id=v.get();memo.emplace(q,id);return id;
}
unordered_map<Q,bool> inc;
bool sub(int a,int b){
 if(!a||a==b)return true;if(!b)return false;
 Q q=key(0,a,b);if(auto it=inc.find(q);it!=inc.end())return it->second;
 auto &r=rows[b];bool ok=true;
 for(unsigned x:rows[a]){
   auto it=lower_bound(r.begin(),r.end(),x);
   while(it!=r.end()&&(*it>>12)==(x>>12)&&(*it&x)!=x)++it;
   if(it==r.end()||(*it>>12)!=(x>>12)){ok=false;break;}
 }
 inc.emplace(q,ok);return ok;
}
bool below(const Tab& a,const Tab& b){for(int w=0;w<32;w++)if(!sub(a[w],b[w]))return false;return true;}
enum Kind{Edge,Disk,Sector,Chain};
struct Node{Tab t;int i,j,op,a,b;};
deque<Node> nodes(1);using IDs=vector<int>;IDs B[4][9][9][3];
bool verify=false,unlimited;int cap;long long checks[4]{};
bool span(int i,int j){return i<j||(i==7&&j==7);}
int label(int i){return (i+1)%9;}
bool legal(int i,int j){
 int a=label(i),b=label(j);
 return span(i,j)&&!(a==1&&(b==6||b==7))&&!(a==2&&b==6)&&!(a==3&&(b==5||b==6));
}
bool insert(int u,int i,int j,int h,const Tab& t,int op,int a,int b){
 auto &z=B[u][i][j][h];if(verify)checks[u]++;
 for(int n:z)if(below(nodes[n].t,t))return false;
 if(verify){cerr<<"uncovered final image"<<endl;abort();}
 z.erase(remove_if(z.begin(),z.end(),[&](int n){return below(t,nodes[n].t);}),z.end());
 z.push_back(nodes.size());nodes.push_back({t,i,j,op,a,b});return true;
}
void base(int i,int j){
 Tab t;for(int w=0;w<32;w++){Build v;
 for(int x=0;x<4;x++)for(int y=0;y<4;y++){
   if((i!=7&&x!=W[w][label(i)]-'0')||(j!=7&&y!=W[w][label(j)]-'0'))continue;
   v.add(x,y,0,i==7?1<<y:15,j==7?1<<x:15,0);
 }t[w]=v.get();}insert(Edge,i,j,0,t,BASE,0,0);
}
void stage(int i,int j,int h){
 if(!h&&(j==i+1||(i==6&&j==8)||(i==7&&j==7)))base(i,j);
 unordered_set<Q> seen;bool change;
 auto calc=[&](int u,int op,int a,int b){
   if(!seen.insert(key(op,a,b)).second)return;
   Tab t;for(int w=0;w<32;w++)t[w]=image(op,nodes[a].t[w],b?nodes[b].t[w]:0);
   if(insert(u,i,j,h,t,op,a,b))change=true;
 };
 do{
   change=false;
   for(int k=i;k<=j;k++)if(span(i,k)&&span(k,j))for(int g=0;g<=h;g++){
     int f=h-g;
     if(legal(i,j))for(int u:{Edge,Disk})for(int v:{Edge,Disk}){
       IDs A=B[u][i][k][g],D=B[v][k][j][f];
       for(int a:A)for(int b:D){calc(Disk,u==Edge&&v==Edge?EAR:T,a,b);calc(Disk,M,a,b);}
     }
     if(unlimited||h<cap)for(int u:{Sector,Chain}){
       IDs A=B[u][i][k][g],D=B[Sector][k][j][f];
       for(int a:A)for(int b:D)calc(Chain,C,a,b);
     }
   }
   if(legal(i,j)){
     if(unlimited||h<cap)for(int u:{Edge,Disk}){
       IDs A=B[u][i][j][h];for(int a:A){calc(Sector,S,a,0);calc(Sector,SM,a,0);}
     }
     if(unlimited||h>0){
       IDs A=B[Chain][i][j][unlimited?0:h-1];for(int a:A){calc(Disk,H,a,0);calc(Disk,HM,a,0);}
     }
   }
 }while(change);
}
void tree(int n){
 auto &d=nodes[n];const char*names[]={"T","T*","T","S","S*","C","H","H*","E"};
 cout<<names[d.op];if(d.op==BASE){cout<<label(d.i)<<label(d.j);return;}
 cout<<"(";tree(d.a);if(d.b){cout<<",";tree(d.b);}cout<<")";
}
int main(int argc,char**argv){
 cap=stoi(argv[1]);unlimited=cap<0;if(unlimited)cap=0;
 int empty=intern({});assert(empty==0);
 for(int m=0;m<16;m++)sat[m]=__builtin_popcount(unsigned(m))>=3?15:m;
 for(int pass=0;pass<2;pass++){verify=pass;
   for(int l=0;l<=8;l++)for(int i=0;i+l<=8;i++)if(span(i,i+l))
     for(int h=0;h<=cap;h++)stage(i,i+l,h);
 }
 for(int u=0;u<4;u++){
   int z=0;for(int i=0;i<9;i++)for(int j=0;j<9;j++)for(int h=0;h<=cap;h++)z+=B[u][i][j][h].size();
   cout<<"EDSC"[u]<<" retained "<<z<<" final images covered "<<checks[u]<<endl;
 }
 for(int h=0;h<=cap;h++){
   map<int,int> hist;
   for(int n:B[Disk][0][8][h]){
     int count=0,last=-1;for(int w=0;w<32;w++)if(nodes[n].t[w]){count++;last=w;}
     hist[count]++;if(count<=1){cout<<"REP "<<(unlimited?-1:h)<<" "<<(count?W[last]:"EMPTY")<<" ";tree(n);cout<<endl;}
   }
   cout<<"root "<<(unlimited?-1:h);for(auto [k,v]:hist)cout<<" "<<k<<":"<<v;cout<<endl;
 }
}
'''.replace("WORDS", ",".join('"'+w+'"' for w in W))

L = [tuple(map(int,f)) for f in "019 089 126 167 179 236 345 356 789".split()]
LM = [f for f in L if f not in [(0,8,9),(7,8,9)]]
def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}

def check(tree, expected, budget):
    leaves = re.findall(r'E([0-8])([0-8])',tree)
    raw = [int(a) for a,b in leaves] + [int(leaves[-1][1])]
    assert all(int(b)==v for (a,b),v in zip(leaves,raw[1:]))
    assert raw == list(range(1,8))+[8]*(len(raw)-8)+[0]
    bd = list(range(1,8))+list(range(10,10+len(raw)-8))+[0]
    z = max(9,max(bd))+1
    pos=0
    toks=iter(re.findall(r'E[0-8][0-8]|[THSC]\*?|[(),]',tree))
    fs=[]; ms=[]; hs=[]
    def face(f,m):
        assert len(set(f))==3
        fs.append(f)
        if m: ms.append(f)
    def parse(h=None):
        nonlocal pos,z
        op=next(toks)
        if op[0]=='E':
            assert op=='E'+str(raw[pos])+str(raw[pos+1])
            pos+=1
            return bd[pos-1],bd[pos]
        assert next(toks)=='('
        if op[0]=='H':
            t=z;z+=1;hs.append(t)
            x,y=parse(t)
            face((x,y,t),op.endswith('*'))
        elif op[0]=='S':
            assert h in hs
            x,y=parse()
            face((x,y,h),op.endswith('*'))
        else:
            assert op in ('C','T','T*')
            x,k=parse(h);assert next(toks)==','
            k2,y=parse(h);assert k2==k
            if op!='C':face((x,k,y),op.endswith('*'))
        assert next(toks)==')'
        return x,y
    assert parse()==(1,0) and next(toks,None) is None and pos==len(leaves)
    er=edges(fs)
    assert edges(L)&er=={(i,i+1) for i in range(7)}
    assert not er.intersection(combinations(hs,2))
    assert len(fs)==len(bd)-2+2*len(hs) and (budget<0 or len(hs)==budget)
    multiplicities=Counter(tuple(sorted(e)) for f in fs for e in combinations(f,2))
    rim={tuple(sorted(e)) for e in zip(bd,bd[1:]+bd[:1])}
    assert all(t==(1 if e in rim else 2) for e,t in multiplicities.items())
    ns=[set() for _ in range(z+len(LM)+len(ms))]
    for a,b in er|edges(L):ns[a].add(b);ns[b].add(a)
    for i,f in enumerate(LM+ms,z):
        ns[i].update(f)
        for v in f:ns[v].add(i)
    def var(v,c):return 4*v+c+1
    cnf=[]
    for v,N in enumerate(ns):
        cs=[var(v,c) for c in range(4)]
        cnf.append(cs);cnf.extend([-a,-b] for a,b in combinations(cs,2))
        for avoid in combinations(range(4),min(3,len(N))-1):
            cnf.append([var(u,c) for u in N for c in range(4) if c not in avoid])
    got=[];win=None
    with Minisat22(bootstrap_with=cnf) as solver:
        for w in W:
            if solver.solve(assumptions=[var(v,int(c)) for v,c in enumerate(w)]):
                got.append(w);model=set(solver.get_model())
                win=[next(c for c in range(4) if var(v,c) in model) for v in range(len(ns))]
                assert all(len({win[v] for v in N})>=min(3,len(N)) for N in ns)
        if expected=="EMPTY":
            print("empty root, unrestricted SAT?",solver.solve(),"tree",tree,flush=True)
    assert got==([] if expected=="EMPTY" else [expected]),(expected,got,tree)
    return (len(ns),expected,bd,hs,fs,ms,win)

with TemporaryDirectory() as d:
    p=Path(d)
    (p/"w.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"w.cpp"),"-o",str(p/"w")],check=True)
    for mode in [-1,2]:
        print("mode",mode,flush=True)
        ts=time.monotonic()
        r=subprocess.run([str(p/"w"),str(mode)],capture_output=True,text=True,timeout=140,check=True)
        reps=[]
        for ln in r.stdout.splitlines():
            if ln.startswith("REP "):
                _,b,w,tr=ln.split()
                reps.append((int(b),w,tr))
            else:print(ln,flush=True)
        stats=Counter();examples=[];langs={}
        for b,w,tr in reps:
            ex=check(tr,w,b)
            stats[b,len(ex[3])]+=1
            langs.setdefault(b,set()).add(w)
            if len(ex[3])==2:examples.append(ex)
        print("SAT cross-checks",32*len(reps),"singleton accepted",sum(w!="EMPTY" for _,w,_ in reps),
              "by (budget,hubs)",sorted(stats.items()),"distinct words",[(b,len(v)) for b,v in langs.items()],
              "elapsed",round(time.monotonic()-ts,2),flush=True)
        if examples:print("smallest exact-two example: (n,word,boundary,hubs,faces,marked,full coloring)",min(examples),flush=True)
```
